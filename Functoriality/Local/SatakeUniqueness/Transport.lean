/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Basic
public import Functoriality.Local.SatakeUniqueness.CentralizerParametrization
public import Functoriality.Local.SatakeUniqueness.Character
import Functoriality.Local.ChangeOfBorel
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.Weights
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.DominantRepresentative

/-!
# Cocharacters of the split torus in the cocharacter lattice of the root datum

Let `𝒢` be a reductive model of `G` over the ring of integers of `F_v`, let `T` be a maximal split torus of `𝒢`, and let
`ψ` be a regular cocharacter of `T`. Let `D` be the root datum of `G` over the algebraic closure of `F`, with the
lattice `Y` of cocharacters, and let `i` be an embedding of the algebraic closure of `F` into the algebraic closure of
`F_v`.

The definition of the Satake parameter compares a dominant cocharacter over `F_v` with a dominant element of `Y` to
which it is conjugate over the algebraic closure of `F_v`. For the cocharacters of `T` this relation is given by one
homomorphism `f` from `T.CocharacterGroup` to `Y`, because one element of the group conjugates all of them. The
structure `IsCocharacterTransport D i ψ f` contains the two properties that we need: the cocharacters `μ` and `f μ` are
conjugate, by an element that does not depend on `μ`, and `f` maps the closed chamber of `ψ` to the dominant coweights.

* `exists_isCocharacterTransport`: such a homomorphism exists.
* `IsCocharacterTransport.geometric_generic`: it is unique. It is given by the parametrization of the cocharacters of
  the maximal torus `Z(ψ)` by the lattice `Y`.
* `IsCocharacterTransport.exists_weylGroup`: the action of an element of the relative Weyl group on the cocharacters of
  `T` is the restriction of an element of the Weyl group of `D`.
* `IsCocharacterTransport.satakeCharacter_eq`: the condition on the point `τ` of the dual torus in the definition of the
  Satake parameter means that `χ (μ(ϖ)) = τ (f μ)` for all cocharacters `μ` of `T`.

## The proof

The centralizer `Z(ψ)` is a maximal torus over the algebraic closure of `F_v`, and `P(ψ)` is a Borel subgroup. So a
point of `G` conjugates them to the maximal torus and to the Borel subgroup of `D`, and the lattice `Y` parametrizes the
cocharacters of `Z(ψ)` (`IsCentralizerParametrization`). We write `j y` for the cocharacter that belongs to `y`. The
cocharacters of `T` have values in `Z(ψ)`. So there is a homomorphism `f` such that `j (f μ)` is the base change of `μ`
for every `μ`, and it is a transport.

A cocharacter `l` of `Z(ψ)` with `P(ψ) ⊆ P(l)` is determined by the dominant element of `Y` to which it is conjugate.
This is the case for every cocharacter in the closed chamber of `ψ`, and the closed chamber generates the group of
cocharacters. Hence the transport is unique. The same argument proves the statement on the Weyl group: let `w` be an
element of the relative Weyl group, and choose an element `s` of the Weyl group of `D` such that `s (f (w ψ))` is
dominant. Then `s (f (w μ))` is dominant for all `μ` in the closed chamber of `ψ`, and it is conjugate to `f μ`. So it
is equal to `f μ`. The last statement holds on the closed chamber by definition, and both sides are homomorphisms.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) (i : PlaceEmbedding v)
  {𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v)} {T : MaximalSplitTorus 𝒢}

/-- The homomorphism `f` from the cocharacters of the split torus `T` to the cocharacter lattice `Y` of the root datum
is a **transport** for the regular cocharacter `ψ`: one element of the group over the algebraic closure of `F_v`
conjugates every cocharacter `μ` of `T` to the cocharacter `f μ`, and `f μ` is dominant if `μ` lies in the closed
chamber of `ψ`. -/
structure IsCocharacterTransport (ψ : T.CocharacterGroup) (f : T.CocharacterGroup →* Multiplicative Y) : Prop where
  /-- One element `g` conjugates all cocharacters `μ` of the split torus to the cocharacters `f μ`. -/
  exists_conj : ∃ g : Points G (AlgebraicClosure v.Completion), ∀ (μ : T.CocharacterGroup)
    (c : (AlgebraicClosure v.Completion)ˣ), IsTorusCocharacterValue D i (f μ).toAdd c
      (g * LocalCocharacter.eval (T.generic μ) (AlgebraicClosure v.Completion) c * g⁻¹)
  /-- The cocharacters in the closed chamber of `ψ` are mapped to dominant coweights. -/
  isDominantCoweight : ∀ μ, T.IsDominant ψ μ → IsDominantCoweight D (f μ).toAdd

/-- Every element of `Y` has a dominant translate under the Weyl group. -/
private theorem exists_mem_weylGroup_isDominantCoweight (y : Y) :
    ∃ u ∈ D.rootDatum.weylGroup, IsDominantCoweight D (RootPairing.Equiv.autFlip D.rootDatum u • y) := by
  have := D.finite_index
  have : (RootPairing.flip D.rootDatum).IsReduced := RootPairing.flip_isReduced _
  obtain ⟨⟨w, hw⟩, h⟩ := (RootPairing.flip D.rootDatum).dominantRepresentative_mem_orbit D.base.flip y
  obtain ⟨u, rfl⟩ := (RootPairing.Equiv.autFlip D.rootDatum).surjective w
  refine ⟨u, RootPairing.Equiv.autFlip_mem_weylGroup_iff.mp hw, fun a ha ↦ ?_⟩
  have hy := (RootPairing.mem_dominantChamber_flip_iff _ _ _).mp
    ((RootPairing.flip D.rootDatum).dominantRepresentative_mem_dominantChamber D.base.flip y) a ha
  rw [← h] at hy
  exact hy

variable {D i} [IsGlobalFunctionField k F] {ψ : T.CocharacterGroup} {f : T.CocharacterGroup →* Multiplicative Y}

omit [IsGlobalFunctionField k F] in
/-- Two homomorphisms on the group of cocharacters of `T` that agree on the closed chamber of `ψ` are equal: the sum of
any cocharacter and of a large multiple of `ψ` lies in the closed chamber. -/
private theorem eq_of_forall_isDominant {A : Type*} [Group A] {f f' : T.CocharacterGroup →* A}
    (h : ∀ μ, T.IsDominant ψ μ → f μ = f' μ) : f = f' := by
  ext μ
  obtain ⟨a, ha⟩ := exists_forall_pairing_pow_mul ψ μ
  have h₁ : f (ψ ^ a) = f' (ψ ^ a) := by
    rw [map_pow, map_pow, h ψ fun χ _ hχ ↦ hχ.le]
  have h₂ := h (ψ ^ a * μ) fun χ hχ h₀ ↦ (((ha a le_rfl χ hχ).1.mpr (.inl h₀))).le
  rw [map_mul, map_mul, h₁] at h₂
  exact mul_left_cancel h₂

/-- A cocharacter in the closed chamber of a regular cocharacter `ψ` is dominant for the Borel subgroup `P(ψ)`. -/
theorem MaximalSplitTorus.isDominant_generic (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    {μ : T.CocharacterGroup} (h : T.IsDominant ψ μ) :
    LocalCocharacter.IsDominant (T.generic μ) (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) := by
  refine ⟨fun b hb ↦ ?_, h.parabolicDefiningHopfIdeal_le h𝒢 hψ⟩
  rw [← T.cocharacter_genericMap] at hb ⊢
  exact RingHom.mem_ker.mp ((T.genericMap.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ).trans
    (T.genericMap.ker_le_ker_cocharacter μ) (HopfIdeal.mem_toIdeal.mpr hb))

omit [IsGlobalFunctionField k F] in
/-- The cocharacters of `T` have values in `Z(ψ)`, also over the algebraic closure. -/
theorem MaximalSplitTorus.pointsHom_geometric_generic_mem_levi (ψ μ : T.CocharacterGroup)
    (c : (AlgebraicClosure v.Completion)ˣ) :
    Cocharacter.pointsHom (AlgebraicClosure v.Completion) (LocalCocharacter.geometric (T.generic μ)) c ∈
      Cocharacter.levi (AlgebraicClosure v.Completion) (LocalCocharacter.geometric (T.generic ψ)) := by
  rw [LocalCocharacter.geometric, LocalCocharacter.geometric, ← Cocharacter.baseChangePointsMulEquiv_pointsHom,
    Cocharacter.baseChangePointsMulEquiv_mem_levi_iff]
  exact T.pointsHom_generic_mem_levi μ ψ c

/-- **A transport is unique.** Let `j` be a parametrization of the cocharacters of the maximal torus `Z(ψ)` over the
algebraic closure by the lattice `Y`. If `f` is a transport for `ψ`, then every cocharacter `μ` of `T` is the
cocharacter `j (f μ)` over the algebraic closure. -/
theorem IsCocharacterTransport.geometric_generic (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hf : IsCocharacterTransport D i ψ f)
    {j : Y → GeometricCocharacter G v} (hj : IsCentralizerParametrization D i (T.generic ψ) j)
    (μ : T.CocharacterGroup) : j (f μ).toAdd = LocalCocharacter.geometric (T.generic μ) := by
  obtain ⟨g, hg⟩ := hf.exists_conj
  refine GeometricCocharacter.ext_eval fun c ↦ ?_
  -- both sides are homomorphisms in `μ`, so we may assume that `μ` lies in the closed chamber
  let f₁ : T.CocharacterGroup →* Points G (AlgebraicClosure v.Completion) :=
    .mk' (fun μ ↦ (j (f μ).toAdd).eval c) fun μ μ' ↦ by rw [map_mul, toAdd_mul, hj.eval_add]
  let f₂ : T.CocharacterGroup →* Points G (AlgebraicClosure v.Completion) :=
    .mk' (fun μ ↦ (LocalCocharacter.geometric (T.generic μ)).eval c) fun μ μ' ↦ by
      simp only [GeometricCocharacter.eval_geometric, LocalCocharacter.eval, MonoidHom.comp_apply,
        T.pointsHom_generic_mul, map_mul]
  refine DFunLike.congr_fun (eq_of_forall_isDominant (ψ := ψ) (f := f₁) (f' := f₂) fun μ hμ ↦ ?_) μ
  refine congrArg (fun l ↦ GeometricCocharacter.eval l c) (hj.eq_of_isConjugateTo _ _
    (T.pointsHom_geometric_generic_mem_levi ψ μ)
    (LocalCocharacter.parabolicDefiningHopfIdeal_geometric_mono (T.isDominant_generic h𝒢 hψ hμ).parabolic_le)
    (hf.isDominantCoweight μ hμ) ?_)
  exact (GeometricCocharacter.isConjugateTo_geometric_iff _ _ _ _).mpr ⟨g, hg μ⟩

/-- For every regular cocharacter of the split torus there is a transport to the cocharacter lattice of the root
datum. -/
theorem exists_isCocharacterTransport (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) :
    ∃ f, IsCocharacterTransport D i ψ f := by
  obtain ⟨j, hj⟩ := exists_isCentralizerParametrization D i (hψ.isBorelOver h𝒢) hψ.isMaximalTorus_generic
  choose f hf using fun μ ↦ (hj.forall_mem_levi_iff _).mp (T.pointsHom_geometric_generic_mem_levi ψ μ)
  have hmul (μ μ' : T.CocharacterGroup) : f (μ * μ') = f μ + f μ' := by
    refine hj.injective (GeometricCocharacter.ext_eval fun c ↦ ?_)
    rw [hj.eval_add, hf, hf, hf]
    simp only [GeometricCocharacter.eval_geometric, LocalCocharacter.eval, MonoidHom.comp_apply,
      T.pointsHom_generic_mul, map_mul]
  obtain ⟨g, hg⟩ := hj.exists_conj
  refine ⟨.mk' (fun μ ↦ Multiplicative.ofAdd (f μ)) fun μ μ' ↦ congrArg _ (hmul μ μ'), ⟨g, fun μ c ↦ ?_⟩, fun μ hμ ↦ ?_⟩
  · rw [← GeometricCocharacter.eval_geometric, ← hf]
    exact hg _ c
  · refine (hj.parabolic_le_geometric_iff _).mp ?_
    rw [MonoidHom.mk'_apply, toAdd_ofAdd, hf]
    exact LocalCocharacter.parabolicDefiningHopfIdeal_geometric_mono (T.isDominant_generic h𝒢 hψ hμ).parabolic_le

/-- The transport of the action of an element of the relative Weyl group is the action of an element of the Weyl group
of the root datum. -/
theorem IsCocharacterTransport.exists_weylGroup (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hf : IsCocharacterTransport D i ψ f)
    {w : MulAut T.CocharacterGroup} (hw : w ∈ T.weylGroup) :
    ∃ s ∈ D.rootDatum.weylGroup, ∀ μ, (f (w μ)).toAdd = RootPairing.Equiv.autFlip D.rootDatum s • (f μ).toAdd := by
  obtain ⟨j, hj⟩ := exists_isCentralizerParametrization D i (hψ.isBorelOver h𝒢) hψ.isMaximalTorus_generic
  have hjf := hf.geometric_generic h𝒢 hψ hj
  obtain ⟨g, hg⟩ := hf.exists_conj
  -- a point `n` over `F_v` that conjugates every cocharacter `μ` to `w μ`
  obtain ⟨n, -, hconj⟩ := T.mem_weylGroup_iff.mp hw
  obtain ⟨s, hs, hdom⟩ := exists_mem_weylGroup_isDominantCoweight D (f (w ψ)).toAdd
  -- the translate of `f (w μ)` by `s` is `f μ` for `μ` in the closed chamber
  have hchamber (μ : T.CocharacterGroup) (hμ : T.IsDominant ψ μ) :
      RootPairing.Equiv.autFlip D.rootDatum s • (f (w μ)).toAdd = (f μ).toAdd := by
    refine hj.injective ((hj.eq_of_isConjugateTo _ _ (T.pointsHom_geometric_generic_mem_levi ψ μ)
      (LocalCocharacter.parabolicDefiningHopfIdeal_geometric_mono
        (T.isDominant_generic h𝒢 hψ hμ).parabolic_le) (fun a ha ↦ ?_) ?_).trans (hjf μ).symm)
    · -- `P(w ψ)` lies in `P(w μ)`, so every root that is nonnegative on `f (w ψ)` is nonnegative on `f (w μ)`
      have hle : Cocharacter.parabolicDefiningHopfIdeal (T.generic (w μ)) ≤
          Cocharacter.parabolicDefiningHopfIdeal (T.generic (w ψ)) := by
        rw [← hconj, ← hconj, BialgHom.parabolicDefiningHopfIdeal_conjCocharacter,
          BialgHom.parabolicDefiningHopfIdeal_conjCocharacter]
        exact HopfIdeal.conjugate_mono n (T.isDominant_generic h𝒢 hψ hμ).parabolic_le
      have hroot := (hj.parabolic_le_iff (f (w ψ)).toAdd (f (w μ)).toAdd).mp (by
        rw [hjf, hjf]
        exact LocalCocharacter.parabolicDefiningHopfIdeal_geometric_mono hle)
      have h₁ : D.rootDatum.root a = s • (s⁻¹ • D.rootDatum.root a) := (smul_inv_smul _ _).symm
      have h₂ := hdom a ha
      rw [h₁, toLinearMap_smul_autFlip_smul, ← RootPairing.Equiv.root_indexEquiv_eq_smul] at h₂ ⊢
      exact hroot _ h₂
    · -- the cocharacter `μ` is the conjugate of `w μ` by `n⁻¹`, and `w μ` is conjugate to `f (w μ)`
      have h : LocalCocharacter.IsConjugateTo D (T.generic (w μ)) i (f (w μ)).toAdd := ⟨g, hg (w μ)⟩
      replace h := h.conjugate ((localPointsEquiv G v).symm n⁻¹)
      rw [ContinuousMulEquiv.apply_symm_apply, ← hconj, BialgHom.conjCocharacter_conjCocharacter, inv_mul_cancel,
        BialgHom.conjCocharacter_one] at h
      exact ((GeometricCocharacter.isConjugateTo_geometric_iff _ _ _ _).mpr h).weylGroup_smul hs
  -- both sides are homomorphisms in `μ`
  let f' : T.CocharacterGroup →* Multiplicative Y := (AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv Y
    (RootPairing.Equiv.autFlip D.rootDatum s))).toMonoidHom.comp (f.comp w.toMonoidHom)
  have key : f' = f := eq_of_forall_isDominant (ψ := ψ) fun μ hμ ↦ congrArg Multiplicative.ofAdd (hchamber μ hμ)
  refine ⟨s⁻¹, inv_mem hs, fun μ ↦ ?_⟩
  have h := congrArg Multiplicative.toAdd (DFunLike.congr_fun key μ)
  rw [← h, map_inv]
  exact (inv_smul_smul _ _).symm

/-- **The condition on the Satake parameter, for the cocharacters of the split torus.** Let `χ` be a character of the
Borel subgroup `P(ψ)(F_v)`, and let `τ` be a homomorphism from `Y` to `ℂˣ` such that `χ (l(ϖ)) = τ y` for all dominant
cocharacters `l` over `F_v` and all dominant `y ∈ Y` that are conjugate to `l`. Then `χ (μ(ϖ)) = τ (f μ)` for all
cocharacters `μ` of the split torus. -/
theorem IsCocharacterTransport.satakeCharacter_eq (h𝒢 : 𝒢.IsReductive)
    (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ)) (hf : IsCocharacterTransport D i ψ f)
    {χ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) →* ℂˣ}
    {τ : Multiplicative Y →* ℂˣ} {u : v.Completionˣ} (hu : v.completionPlace.ord (u : v.Completion) = 1)
    (h : ∀ (l : LocalCocharacter G v) (y : Y),
      l.IsDominant (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ)) → IsDominantCoweight D y →
        l.IsConjugateTo D i y → ∀ (ϖ : v.Completionˣ)
          (b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal (T.generic ψ))),
          v.completionPlace.ord (ϖ : v.Completion) = 1 → (b : Points G v.Completion) = l.eval v.Completion ϖ →
            χ b = τ (Multiplicative.ofAdd y)) (μ : T.CocharacterGroup) :
    T.satakeCharacter ψ χ u μ = τ (f μ) := by
  obtain ⟨g, hg⟩ := hf.exists_conj
  refine DFunLike.congr_fun (eq_of_forall_isDominant (ψ := ψ) (f' := τ.comp f) fun μ hμ ↦ ?_) μ
  exact h (T.generic μ) (f μ).toAdd (T.isDominant_generic h𝒢 hψ hμ) (hf.isDominantCoweight μ hμ) ⟨g, hg μ⟩ u _ hu rfl

end Functoriality
