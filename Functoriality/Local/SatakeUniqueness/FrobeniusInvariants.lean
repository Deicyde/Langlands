/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.SatakeUniqueness.Transport
public import Functoriality.Weil.Global
import Functoriality.Group.DescentCocharacter
import Functoriality.Local.ChangeOfFrobenius
import Functoriality.Local.ReductiveModel.Regular
import Functoriality.Local.ReductiveModel.UnramifiedSplitting
import Functoriality.Local.SatakeUniqueness.WeylGroup
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# The cocharacters that are fixed by Frobenius

Let `𝒢` be a reductive model of `G` over the ring of integers of `F_v`, let `T` be a maximal split torus of `𝒢`, and let
`f` be a transport of the cocharacters of `T` to the lattice `Y` of cocharacters of the root datum
(`IsCocharacterTransport`). The absolute Galois group of `F` acts on `Y` and preserves the dominant elements. This file
shows that the image of `f` consists of the elements of `Y` that are fixed by a geometric Frobenius element at `v`
(`IsCocharacterTransport.mem_range_iff`).

## The proof

The lattice `Y` parametrizes the cocharacters of the maximal torus `Z(ψ)` over the algebraic closure of `F_v`
(`IsCentralizerParametrization`). We write `j y` for the cocharacter that belongs to `y`. For a cocharacter `μ` of `T`
the cocharacter `j (f μ)` is the base change of `μ` (`IsCocharacterTransport.geometric_generic`).

Let `g` be an element of the absolute Galois group of `F_v` with image `s` in the absolute Galois group of `F`. Then
`j (s y)` is the transform of `j y` by `g` (`IsCentralizerParametrization.apply_dualGaloisAction_smul`). Both sides are
homomorphisms in `y`, so it suffices to prove this for dominant elements `y`. The transform of `j y` has values in
`Z(ψ)` and is dominant for `P(ψ)`, because these subgroups are defined over `F_v`, and it is conjugate to `s y`. Since
`s y` is dominant, there is only one such cocharacter of `Z(ψ)`.

So `y` is fixed by the Frobenius element if and only if the cocharacter `j y` is. The cocharacters of `T` are defined
over `F_v`, so they are fixed. Conversely, the torus `Z(ψ)` has a smooth model over the ring of integers whose special
fibre is a torus. So it splits over a finite unramified extension of `F_v`, and the Frobenius element generates the
Galois group of this extension. Hence a cocharacter of `Z(ψ)` that is fixed by the Frobenius element is defined over
`F_v` (`IsRegularCocharacter.exists_baseChangeCocharacter_eq`). All cocharacters of `Z(ψ)` over `F_v` are cocharacters
of `T` (`MaximalSplitTorus.exists_eq_generic`).

The group `G` is not assumed to be unramified at `v` in the sense of the definition `IsUnramifiedAt`. The part of this
property that the proof needs is a consequence of the existence of the reductive model.
-/

@[expose] public section

open CategoryTheory TauCeti ValuativeRel WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### The action of the Galois group on the cocharacters of `Z(ψ)` -/

section Parametrization

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] {D : AbsoluteRootData G ι X Y} {i : PlaceEmbedding v}
  {ψ : LocalCocharacter G v} {j : Y → GeometricCocharacter G v}

/-- The action of the Galois group on the cocharacters of `Z(ψ)` that belong to dominant elements of `Y`. -/
private theorem apply_smul_of_isDominantCoweight (hj : IsCentralizerParametrization D i ψ j)
    {g : Field.absoluteGaloisGroup v.Completion} {s : Field.absoluteGaloisGroup F}
    (h : ∀ x : AlgebraicClosure F, i (s • x) = g • i x) {y : Y} (hy : IsDominantCoweight D y) :
    j (RootPairing.dualGaloisAction D.galoisAction s • y) =
      (j y).scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g) := by
  let σ : AlgebraicClosure v.Completion ≃ₐ[v.Completion] AlgebraicClosure v.Completion :=
    Field.absoluteGaloisGroup.toAlgEquiv g
  let e := AlgHom.baseChangePointsMulEquiv (k := v.Completion) (K := AlgebraicClosure v.Completion)
    (A := (localGroup G v).obj) (R := AlgebraicClosure v.Completion)
  refine hj.eq_of_isConjugateTo _ _ (fun c ↦ ?_) ?_ (hy.galoisAction_smul s)
    (GeometricCocharacter.IsConjugateTo.scalarConjCocharacter (hj.exists_conj.imp fun p hp ↦ hp y) h)
  · -- the values lie in `Z(ψ)`, because this group is defined over `F_v`
    obtain ⟨c', rfl⟩ : ∃ c', Units.map (σ : AlgebraicClosure v.Completion →* AlgebraicClosure v.Completion) c' = c :=
      ⟨Units.map (σ.symm : AlgebraicClosure v.Completion →* AlgebraicClosure v.Completion) c,
        Units.ext (σ.apply_symm_apply _)⟩
    have h₁ := BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom σ (j y) (φ := σ.toAlgHom) (fun _ ↦ rfl) c'
    have h₂ : e.symm (Cocharacter.pointsHom _ (j y) c') ∈ Cocharacter.levi (AlgebraicClosure v.Completion) ψ := by
      rw [← Cocharacter.baseChangePointsMulEquiv_mem_levi_iff (S := AlgebraicClosure v.Completion),
        MulEquiv.apply_symm_apply]
      exact (hj.forall_mem_levi_iff (j y)).mpr ⟨y, rfl⟩ c'
    have h₃ := Cocharacter.levi_le_comap σ.toAlgHom h₂
    rwa [Subgroup.mem_comap, h₁, ← Cocharacter.baseChangePointsMulEquiv_mem_levi_iff
      (S := AlgebraicClosure v.Completion), MulEquiv.apply_symm_apply] at h₃
  · -- the group `P(ψ)` is defined over `F_v`, too, and it is reduced, so we can compare the points
    have := (D.reductive.baseChange (K := v.Completion) |>.baseChange (K := AlgebraicClosure v.Completion)).smooth
    have : Algebra.Smooth (AlgebraicClosure v.Completion)
        (CommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion)
          (localGroup G v)).obj (Cocharacter.parabolicDefiningHopfIdeal ψ.geometric)) :=
      inferInstanceAs (Algebra.Smooth (AlgebraicClosure v.Completion)
        ((FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)).obj ⧸
          (Cocharacter.parabolicDefiningHopfIdeal ψ.geometric).toIdeal))
    have : IsReduced (CommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.baseChange
        (K := AlgebraicClosure v.Completion) (localGroup G v)).obj
          (Cocharacter.parabolicDefiningHopfIdeal ψ.geometric)) := isReduced_of_smooth (AlgebraicClosure v.Completion) _
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := AlgebraicClosure v.Completion) fun p hp ↦ ?_
    rw [Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hp ⊢
    obtain ⟨p, rfl⟩ := e.surjective p
    have h₁ := Cocharacter.parabolic_le_comap σ.symm.toAlgHom
      ((Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff ψ p).mp hp)
    rw [Subgroup.mem_comap, ← Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff
      (S := AlgebraicClosure v.Completion), ← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at h₁
    have h₂ := CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ ((hj.parabolic_le_geometric_iff y).mpr hy) _ h₁
    rw [Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal] at h₂
    have h₃ := mapValue_mem_parabolic_scalarConjCocharacter σ h₂
    have h₄ : AlgHom.mapValue (H := (localGroup G v).obj) (σ : AlgebraicClosure v.Completion →ₐ[v.Completion] _)
        (AlgHom.mapValue (H := (localGroup G v).obj) σ.symm.toAlgHom p) = p :=
      WithConv.ofConv_injective (AlgHom.ext fun x ↦ by simp)
    rwa [h₄] at h₃

/-- **The action of the Galois group on the cocharacters of `Z(ψ)`.** Let `j` be a parametrization of the cocharacters
of the maximal torus `Z(ψ)` by the lattice `Y`, and let `g` be an element of the Galois group of `F_v` that restricts to
the element `s` of the Galois group of `F` along the embedding `i`. Then the cocharacter `j (s • y)` is the transform of
`j y` by `g`, for the action of `s` on the based root datum. -/
theorem IsCentralizerParametrization.apply_dualGaloisAction_smul (hj : IsCentralizerParametrization D i ψ j)
    {g : Field.absoluteGaloisGroup v.Completion} {s : Field.absoluteGaloisGroup F}
    (h : ∀ x : AlgebraicClosure F, i (s • x) = g • i x) (y : Y) :
    j (RootPairing.dualGaloisAction D.galoisAction s • y) =
      (j y).scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g) := by
  -- the sum of `y` and of a large multiple of a regular dominant element `y₀` is dominant
  obtain ⟨y₀, -, h₀⟩ := hj.exists_eq_geometric
  have hy₀ (a : ι) (ha : a ∈ D.base.support) : 0 < D.rootDatum.toLinearMap (D.rootDatum.root a) y₀ :=
    ((h₀ a).2.mpr (support_subset_posRoots _ _ ha)).lt_of_ne' (h₀ a).1
  let n : ℕ := ∑ a ∈ D.base.support, (D.rootDatum.toLinearMap (D.rootDatum.root a) y).natAbs
  have h₁ : IsDominantCoweight D (n • y₀) := fun a ha ↦ by
    rw [map_nsmul]
    exact nsmul_nonneg (hy₀ a ha).le n
  have h₂ : IsDominantCoweight D (n • y₀ + y) := fun a ha ↦ by
    have hn : (D.rootDatum.toLinearMap (D.rootDatum.root a) y).natAbs ≤ n :=
      Finset.single_le_sum (f := fun a ↦ (D.rootDatum.toLinearMap (D.rootDatum.root a) y).natAbs)
        (fun _ _ ↦ Nat.zero_le _) ha
    have := le_mul_of_one_le_right (Int.natCast_nonneg n) (Order.one_le_iff_pos.mpr (hy₀ a ha))
    rw [map_add, map_nsmul, nsmul_eq_mul]
    omega
  -- both sides are homomorphisms in `y`
  refine GeometricCocharacter.ext_eval fun c ↦ ?_
  have h₃ := congrArg (fun l ↦ GeometricCocharacter.eval l c) (apply_smul_of_isDominantCoweight hj h h₁)
  have h₄ := congrArg (fun l ↦ GeometricCocharacter.eval l c) (apply_smul_of_isDominantCoweight hj h h₂)
  have h₅ : GeometricCocharacter.eval
      ((j (n • y₀ + y)).scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g)) c =
        GeometricCocharacter.eval ((j (n • y₀)).scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g)) c *
          GeometricCocharacter.eval ((j y).scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g)) c := by
    obtain ⟨c, rfl⟩ : ∃ c', Units.map (galoisAlgHom (F := F) g).toMonoidHom c' = c :=
      ⟨Units.map (galoisAlgHom (F := F) g⁻¹).toMonoidHom c, Units.ext (smul_inv_smul g _)⟩
    rw [← GeometricCocharacter.mapValue_eval, ← GeometricCocharacter.mapValue_eval,
      ← GeometricCocharacter.mapValue_eval, hj.eval_add, map_mul]
  dsimp only at h₃ h₄
  rw [smul_add, hj.eval_add, h₅, h₃] at h₄
  exact mul_left_cancel h₄

end Parametrization

/-! ### Frobenius invariants -/

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {D : AbsoluteRootData G ι X Y}
  {𝒢 : IntegralModel.SmoothModel 𝒪[v.Completion] v.Completion (localGroup G v)} {T : MaximalSplitTorus 𝒢}
  {ψ : T.CocharacterGroup} {f : T.CocharacterGroup →* Multiplicative Y}

/-- **The cocharacters of the split torus are the Frobenius invariants**: the image of a transport consists of the
elements of the cocharacter lattice of the root datum that are fixed by a geometric Frobenius element. -/
theorem IsCocharacterTransport.mem_range_iff (h𝒢 : 𝒢.IsReductive) (hψ : IsRegularCocharacter 𝒢 (T.cocharacter ψ))
    {Φ : GeometricFrobenius v} (hf : IsCocharacterTransport D Φ.embedding ψ f) (y : Y) :
    Multiplicative.ofAdd y ∈ f.range ↔
      RootPairing.dualGaloisAction D.galoisAction (WeilGroup.toGalois k F Φ.element) • y = y := by
  obtain ⟨j, hj⟩ := exists_isCentralizerParametrization D Φ.embedding (hψ.isBorelOver h𝒢) hψ.isMaximalTorus_generic
  have hjf := hf.geometric_generic h𝒢 hψ hj
  -- `y` is fixed by `Φ` if and only if the cocharacter `j y` of `Z(ψ)` is fixed by the Frobenius element
  rw [← hj.injective.eq_iff, hj.apply_dualGaloisAction_smul Φ.isWeilRestriction]
  refine ⟨?_, fun hy ↦ ?_⟩
  · -- the cocharacters of `T` are defined over `F_v`
    rintro ⟨μ, hμ⟩
    obtain rfl : (f μ).toAdd = y := congrArg Multiplicative.toAdd hμ
    rw [hjf]
    exact BialgHom.scalarConjCocharacter_baseChangeCocharacter _ _
  · -- a cocharacter of `Z(ψ)` that is fixed by the Frobenius element is defined over `F_v`
    have hΦ : IsArithFrobeniusLift v.Completion (ClassFieldTheory.weilToAbsolute v.Completion Φ.localElement)⁻¹ := by
      rw [← map_inv]
      refine ClassFieldTheory.weilDegree_eq_ofAdd_one_iff.mp ?_
      rw [map_inv, Φ.weilDegree_localElement]
      rfl
    obtain ⟨l, hl, hly⟩ := hψ.exists_baseChangeCocharacter_eq h𝒢 hΦ ((hj.forall_mem_levi_iff _).mpr ⟨y, rfl⟩) hy
    -- so it is a cocharacter of `T`
    obtain ⟨μ, rfl⟩ := T.exists_eq_generic h𝒢 hψ hl
    exact ⟨μ, congrArg Multiplicative.ofAdd (hj.injective ((hjf μ).trans hly))⟩

end Functoriality
