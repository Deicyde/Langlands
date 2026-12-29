/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.Satake
import Functoriality.FunctionField.Adele
import Functoriality.Group.CocharacterPoints
import Functoriality.Group.MaximalTorus.Coordinates
import Functoriality.Group.MaximalTorus.DominantLimit
import Functoriality.Group.UnipotentCompact
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.NumberTheory.LocalField.Topology

/-!
# The point of the dual torus for an unramified character

Let `G` be a connected reductive group over a global function field with the absolute root datum `D` and the cocharacter
lattice `Y`, let `v` be a place, and let `ψ` be a cocharacter of `G` over `F_v` such that `P(ψ)` is a Borel subgroup and
`Z(ψ)` is a maximal torus over the algebraic closure. For an unramified character `χ` of `P(ψ)(F_v)` this file gives a
homomorphism `τ : Y → ℂˣ`, a point of the dual torus, with `χ (l(ϖ)) = τ y` for all cocharacters `l` over `F_v` that are
dominant for `P(ψ)` and conjugate to the dominant cocharacter `y ∈ Y` over the algebraic closure.

## The proof

Over the algebraic closure an element `g₀` conjugates the Borel subgroup `P(ψ)` and its maximal torus `Z(ψ)` to the
Borel subgroup `B` and the torus of `D`. So every `y ∈ Y` gives a cocharacter `ι y = g₀⁻¹ y g₀` of `Z(ψ)`. Let `l` be a
`P(ψ)`-dominant cocharacter over `F_v` that `g` conjugates to a dominant `y`. Then `g P(ψ) g⁻¹` and `B` are Borel
subgroups of `P(y)`, so they are conjugate under `P(y)`. It follows that `l(c)` is the product of `ι y (c)` and of an
element of `U(ψ)`, so `ι y (c)` is the limit of `l(c)` in `Z(ψ)`. In particular `ι y (ϖ)` is a point over `F_v`. The
statement about the limits is `exists_forall_limit_pointsHom_eq`.

The character `χ` is trivial on `U(ψ)(F_v)`, which is a union of compact subgroups. So `χ (l(ϖ)) = χ (ι y (ϖ))`. The
right hand side is a character of the subgroup of all `y ∈ Y` such that `ι y (ϖ)` is defined over `F_v`. It extends to
`Y`, because `ℂˣ` is divisible. The value `χ (l(ϖ))` does not depend on the uniformizer `ϖ`, because the image of the
group of units under `l` is compact.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct Topology WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  (D : AbsoluteRootData G ι X Y) {v : Place k F}

/-! ### Extension of homomorphisms -/

/-- Let `j : L → M` be an injective homomorphism of groups and let `f : A → M` be a homomorphism on an abelian group.
A homomorphism `χ` from `L` to a divisible abelian group gives a homomorphism on the group of all `a` with `f a ∈ j(L)`,
and this homomorphism extends to `A`. -/
private theorem exists_forall_eq_apply {A L M C : Type*} [CommGroup A] [Group L] [Group M] [CommGroup C]
    [IsRootableBy C ℕ] {j : L →* M} (hj : Function.Injective j) (f : A →* M) (χ : L →* C) :
    ∃ τ : A →* C, ∀ a l, f a = j l → χ l = τ a := by
  let χ' : j.range.comap f →* C :=
    χ.comp ((MonoidHom.ofInjective hj).symm.toMonoidHom.comp (f.subgroupComap j.range))
  obtain ⟨τ, hτ⟩ := (Module.Baer.of_isDivisibleBy (Additive C)).extension_property_addMonoidHom
    (j.range.comap f).subtype.toAdditive (j.range.comap f).subtype_injective χ'.toAdditive
  refine ⟨MonoidHom.toAdditive.symm τ, fun a l h ↦ ?_⟩
  have h₁ : (MonoidHom.ofInjective hj).symm (f.subgroupComap j.range ⟨a, l, h.symm⟩) = l :=
    (MulEquiv.symm_apply_eq _).mpr (Subtype.ext h)
  exact (congrArg χ h₁).symm.trans (congr(($hτ (.ofMul ⟨a, l, h.symm⟩)).toMul)).symm

/-! ### Unramified characters -/

section Unramified

variable {ψ : LocalCocharacter G v} {χ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ) →* ℂˣ}

omit [IsGlobalFunctionField k F] in
/-- An unramified character of a closed subgroup of `G(F_v)` is trivial on every element that lies in a compact subgroup
`C` of `G(F_v)`. -/
private theorem apply_eq_one_of_mem_isCompact (hχ : IsUnramifiedCharacter χ)
    {C : Subgroup (WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion))}
    (hC : IsCompact (C : Set (WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion))))
    {b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ)} (hb : localPointsEquiv G v b ∈ C) :
    χ b = 1 := by
  let j : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ) →*
      WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion) :=
    (localPointsEquiv G v).toMulEquiv.toMonoidHom.comp (Subgroup.subtype _)
  have hj : IsClosedEmbedding j := (localPointsEquiv G v).toHomeomorph.isClosedEmbedding.comp
    (isClosed_closedSubgroupPoints _).isClosedEmbedding_subtypeVal
  exact hχ (C.comap j) (hj.isCompact_preimage hC) b hb

/-- An unramified character is trivial on the values of a cocharacter at the units of the ring of integers. -/
private theorem apply_eq_one_of_ord_eq_zero (hχ : IsUnramifiedCharacter χ) {l : LocalCocharacter G v}
    {c : v.Completionˣ} (hc : v.completionPlace.ord (c : v.Completion) = 0)
    {b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ)}
    (hb : localPointsEquiv G v b = Cocharacter.pointsHom v.Completion l c) : χ b = 1 := by
  have : ContinuousMul v.completionPlace.integers :=
    inferInstanceAs (ContinuousMul v.completionPlace.integers.toSubring)
  let f : v.completionPlace.integersˣ →* v.Completionˣ := Units.map v.completionPlace.integers.subtype.toMonoidHom
  have hf : Continuous f := Units.continuous_map continuous_subtypeVal
  refine apply_eq_one_of_mem_isCompact hχ (C := ((Cocharacter.pointsHom v.Completion l).comp f).range)
    (isCompact_range ((continuous_pointsHom l).comp hf)) ⟨ValuationSubring.unitGroupMulEquiv _
      ⟨c, (v.completionPlace.mem_unitGroup_iff_ord_eq_zero c).mpr hc⟩, ?_⟩
  exact (congrArg _ (Units.ext rfl)).trans hb.symm

/-- An unramified character is trivial on the points of the unipotent radical. -/
private theorem apply_eq_one_of_mem_unipotent (hχ : IsUnramifiedCharacter χ)
    {b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ)}
    (hb : localPointsEquiv G v b ∈ Cocharacter.unipotent v.Completion ψ) : χ b = 1 := by
  let P : ParabolicSubgroup (localGroup G v) := ⟨ψ⟩
  obtain ⟨C, hC, -, hbC⟩ := P.exists_isCompact_isOpen_subgroup (Adele.frequently_isUnit_completion v)
    (isCompact_singleton (x := (⟨localPointsEquiv G v b, hb⟩ : P.unipotentPoints v.Completion)))
  exact apply_eq_one_of_mem_isCompact hχ (C := C.map (P.unipotentPoints v.Completion).subtype)
    (hC.image continuous_subtypeVal) ⟨_, hbC rfl, rfl⟩

end Unramified

/-! ### Limits over the algebraic closure -/

omit [IsGlobalFunctionField k F] in
/-- Let `c` be a unit of the algebraic closure. There is a homomorphism `f` from `Y` to the group of points over the
algebraic closure such that `f y` is the limit of `l(c)` along `ψ` for every cocharacter `l` that is dominant for `P(ψ)`
and conjugate to the dominant cocharacter `y`. -/
private theorem exists_forall_limit_eq (i : PlaceEmbedding v) {ψ : LocalCocharacter G v}
    (hB : (Cocharacter.parabolicDefiningHopfIdeal ψ).IsBorelOver v.Completion (localGroup G v).obj)
    (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure v.Completion)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure v.Completion) (Cocharacter.leviDefiningHopfIdeal ψ)))
    (c : (AlgebraicClosure v.Completion)ˣ) :
    ∃ f : Multiplicative Y →*
        WithConv (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)
          →ₐ[AlgebraicClosure v.Completion] AlgebraicClosure v.Completion),
      ∀ (l : LocalCocharacter G v) (y : Y), l.IsDominant (Cocharacter.parabolicDefiningHopfIdeal ψ) →
        IsDominantCoweight D y → l.IsConjugateTo D i y →
          ∀ hc : Cocharacter.pointsHom (AlgebraicClosure v.Completion)
              (l.baseChangeCocharacter (AlgebraicClosure v.Completion)) c ∈
            Cocharacter.parabolic (AlgebraicClosure v.Completion)
              (ψ.baseChangeCocharacter (AlgebraicClosure v.Completion)),
            Cocharacter.limit (AlgebraicClosure v.Completion)
              (ψ.baseChangeCocharacter (AlgebraicClosure v.Completion)) ⟨_, hc⟩ = f (Multiplicative.ofAdd y) := by
  have := D.finite_index
  obtain ⟨r, T, e, hroots, hpoints⟩ := exists_splitMaximalTorus_baseChange_baseChange D (K := v.Completion) i
  have he (x : Multiplicative X) (φ : Multiplicative X →* Multiplicative ℤ) :
      DiagonalizableGroup.pairing (e x) (φ.comp e.symm.toMonoidHom) = DiagonalizableGroup.pairing x φ := by
    simp [DiagonalizableGroup.pairing_def]
  -- the sum of the positive coroots is a regular cocharacter of the torus
  have hρ : ∀ α ∈ Derivation.nontrivialAdjointWeights T.coordinateMap.hom, DiagonalizableGroup.pairing α
      ((D.rootDatum.twoWeylCocharacter D.base).comp e.symm.toMonoidHom) ≠ 0 := by
    intro α hα
    obtain ⟨j, rfl⟩ := (hroots α).mp hα
    rw [he]
    exact D.rootDatum.pairing_ofAdd_root_twoWeylCocharacter_ne_zero D.base j
  have hB' := hB.geometricFiber (AlgebraicClosure v.Completion)
  rw [Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hB'
  rw [Cocharacter.baseChangeHopfIdeal_leviDefiningHopfIdeal] at hT
  obtain ⟨g₀, hg₀⟩ := exists_forall_limit_pointsHom_eq T (ψ := ψ.baseChangeCocharacter (AlgebraicClosure v.Completion))
    D.reductive.baseChange.baseChange hρ hB' hT
  let f : Multiplicative Y →*
        WithConv (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)
          →ₐ[AlgebraicClosure v.Completion] AlgebraicClosure v.Completion) :=
    { toFun y := g₀⁻¹ * Cocharacter.pointsHom _ (T.coordinateMap.hom.cocharacter
        ((D.rootDatum.coweightCocharacter y.toAdd).comp e.symm.toMonoidHom)) c * g₀
      map_one' := by
        rw [toAdd_one, RootPairing.coweightCocharacter_zero, MonoidHom.one_comp, BialgHom.pointsHom_cocharacter_one]
        simp
      map_mul' y z := by
        rw [toAdd_mul, RootPairing.coweightCocharacter_add, MonoidHom.mul_comp, BialgHom.pointsHom_cocharacter_mul]
        group }
  refine ⟨f, fun l y hl hy ⟨g, hg⟩ hc ↦ ?_⟩
  refine hg₀ (l.baseChangeCocharacter _) _ (AlgHom.baseChangePointsMulEquiv (AlgHom.baseChangePointsMulEquiv g))
    ?_ (fun α hα hpos ↦ ?_) ?_ c hc
  · rw [← Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
      ← Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
    exact CommHopfAlgCat.baseChangeHopfIdeal_mono hl.parabolic_le
  · -- a dominant coweight has nonnegative pairings with the positive roots
    obtain ⟨j, rfl⟩ := (hroots α).mp hα
    rw [he] at hpos
    rw [he, toAdd_ofAdd, RootPairing.pairing_ofAdd_coweightCocharacter]
    have hj := (D.rootDatum.pairing_ofAdd_root_twoWeylCocharacter_pos_iff D.base j).mp hpos
    exact RootPairing.map_nonneg_of_mem_posRootCone (D.rootDatum.toLinearMap.flip y).toAddMonoidHom hy
      (root_mem_posRootCone_of_mem_posRoots _ _ hj)
  · -- the conjugate of `l` and the cocharacter `y` have the same values
    refine BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := AlgebraicClosure v.Completion)
      (FaithfulSMul.algebraMap_injective _ _) (Set.infinite_univ.mono fun u _ ↦ ?_)
    obtain ⟨t, ht, htχ⟩ := hg u
    have h := hpoints (D.rootDatum.coweightCocharacter y) u t fun χ ↦ by
      rw [RootPairing.pairing_ofAdd_coweightCocharacter]
      exact htχ χ
    rw [ht, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at h
    have hl' : AlgHom.baseChangePointsMulEquiv (K := v.Completion) (l.eval (AlgebraicClosure v.Completion) u) =
        Cocharacter.pointsHom (AlgebraicClosure v.Completion) l u := MulEquiv.apply_symm_apply _ _
    rw [hl', Cocharacter.baseChangePointsMulEquiv_pointsHom] at h
    rw [Set.mem_ofPred_eq, BialgHom.pointsHom_conjCocharacter, Algebra.ofId_self, AlgHom.mapValue_id,
      MonoidHom.id_apply]
    exact h

/-- **The point of the dual torus for an unramified character.** Let `ψ` be a cocharacter over `F_v` such that `P(ψ)` is
a Borel subgroup and `Z(ψ)` is a maximal torus over the algebraic closure, and let `χ` be an unramified character of
`P(ψ)(F_v)`. There is a homomorphism `τ : Y → ℂˣ` with `χ (l(ϖ)) = τ y` for every uniformizer `ϖ` and every cocharacter
`l` over `F_v` that is dominant for `P(ψ)` and conjugate to the dominant cocharacter `y ∈ Y`. -/
theorem exists_forall_apply_eq_of_isUnramifiedCharacter (i : PlaceEmbedding v) {ψ : LocalCocharacter G v}
    (hB : (Cocharacter.parabolicDefiningHopfIdeal ψ).IsBorelOver v.Completion (localGroup G v).obj)
    (hT : HopfIdeal.IsMaximalTorus (AlgebraicClosure v.Completion)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)).obj
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure v.Completion) (Cocharacter.leviDefiningHopfIdeal ψ)))
    {χ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ) →* ℂˣ} (hχ : IsUnramifiedCharacter χ) :
    ∃ τ : Multiplicative Y →* ℂˣ, ∀ (l : LocalCocharacter G v) (y : Y),
      l.IsDominant (Cocharacter.parabolicDefiningHopfIdeal ψ) → IsDominantCoweight D y → l.IsConjugateTo D i y →
        ∀ (ϖ : v.Completionˣ) (b : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ)),
          v.completionPlace.ord (ϖ : v.Completion) = 1 → (b : Points G v.Completion) = l.eval v.Completion ϖ →
            χ b = τ (Multiplicative.ofAdd y) := by
  -- a uniformizer `ϖ₀` and the homomorphism `f` of limits at `ϖ₀`
  obtain ⟨a, ha, ha₁⟩ := v.completionPlace.exists_ne_zero_ord_eq 1
  let ϖ₀ : v.Completionˣ := Units.mk0 a ha
  let φ : v.Completion →ₐ[v.Completion] AlgebraicClosure v.Completion := Algebra.ofId _ _
  obtain ⟨f, hf⟩ := exists_forall_limit_eq D i hB hT (Units.map φ.toMonoidHom ϖ₀)
  -- the group `Z(ψ)(F_v)` as a subgroup of `P(ψ)(F_v)` and of the group of points over the algebraic closure
  let e := localPointsEquiv G v
  have hP (g : Points G v.Completion) : g ∈ closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ) ↔
      e g ∈ Cocharacter.parabolic v.Completion ψ := by
    rw [closedSubgroupPoints, Subgroup.mem_comap, Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal]
    rfl
  let L : Subgroup (WithConv ((localGroup G v).obj →ₐ[v.Completion] v.Completion)) := Cocharacter.levi v.Completion ψ
  let m : L →* closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ) :=
    (e.symm.toMulEquiv.toMonoidHom.comp L.subtype).codRestrict _ fun s ↦ (hP _).mpr
      ((congrArg (· ∈ Cocharacter.parabolic v.Completion ψ) (e.apply_symm_apply s.1)).mpr
        (Cocharacter.levi_le_parabolic s.2))
  have hm (s : L) : e (m s) = s := e.apply_symm_apply s.1
  let j : L →* WithConv (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)
      →ₐ[AlgebraicClosure v.Completion] AlgebraicClosure v.Completion) :=
    AlgHom.baseChangePointsMulEquiv.toMonoidHom.comp ((AlgHom.mapValue φ).comp L.subtype)
  have hj : Function.Injective j := AlgHom.baseChangePointsMulEquiv.injective.comp
    ((AlgHom.mapValue_injective (algebraMap v.Completion (AlgebraicClosure v.Completion)).injective).comp
      L.subtype_injective)
  obtain ⟨τ, hτ⟩ := exists_forall_eq_apply hj f (χ.comp m)
  refine ⟨τ, fun l y hl hy hly ϖ b hϖ hb ↦ ?_⟩
  have hb' : e b = Cocharacter.pointsHom v.Completion l ϖ := (congrArg e hb).trans
    ((PointTopology.baseChangePointsContinuousMulEquiv_apply _).trans (MulEquiv.apply_symm_apply _ _))
  -- the point `l(ϖ₀)` of `P(ψ)`
  have h₀ : Cocharacter.pointsHom v.Completion l ϖ₀ ∈ Cocharacter.parabolic v.Completion ψ := by
    rw [← Cocharacter.quotientPointsSubgroup_parabolicDefiningHopfIdeal, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro x hx
    rw [Cocharacter.pointsHom_apply, BialgHom.mapDomain_apply_apply, hl.apply_eq_zero x hx, map_zero]
  let b₀ : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ) :=
    ⟨e.symm (Cocharacter.pointsHom v.Completion l ϖ₀),
      (hP _).mpr ((congrArg (· ∈ Cocharacter.parabolic v.Completion ψ) (e.apply_symm_apply _)).mpr h₀)⟩
  have hb₀ : e b₀ = Cocharacter.pointsHom v.Completion l ϖ₀ := e.apply_symm_apply _
  let s : L := ⟨Cocharacter.limit v.Completion ψ ⟨_, h₀⟩, Cocharacter.limit_mem_levi _⟩
  have hdiv (b b' : closedSubgroupPoints G v (Cocharacter.parabolicDefiningHopfIdeal ψ)) :
      e ((b * b'⁻¹ : closedSubgroupPoints G v _) : Points G v.Completion) = e b * (e b')⁻¹ :=
    (map_mul e _ _).trans (congrArg _ (map_inv e _))
  -- the value of `χ` does not change if `l(ϖ)` is replaced by `l(ϖ₀)`, and then by the limit of `l(ϖ₀)`
  have h₁ : χ b = χ b₀ := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine apply_eq_one_of_ord_eq_zero hχ (l := l) (c := ϖ / ϖ₀) ?_ ?_
    · rw [Units.val_div_eq_div_val, Place.ord_div _ ϖ.ne_zero ϖ₀.ne_zero, hϖ]
      exact sub_eq_zero.mpr ha₁.symm
    · rw [map_div, div_eq_mul_inv, ← hb', ← hb₀]
      exact hdiv b b₀
  have h₂ : χ b₀ = χ (m s) := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine apply_eq_one_of_mem_unipotent hχ ?_
    have h := hdiv b₀ (m s)
    rw [hb₀, hm] at h
    exact (congrArg (· ∈ Cocharacter.unipotent v.Completion ψ) h).mpr (Cocharacter.mul_limit_inv_mem_unipotent h₀)
  rw [h₁, h₂]
  refine hτ (Multiplicative.ofAdd y) s ?_
  -- limits commute with the passage to the algebraic closure
  have h₃ : AlgHom.baseChangePointsMulEquiv (AlgHom.mapValue φ (Cocharacter.pointsHom v.Completion l ϖ₀)) =
      Cocharacter.pointsHom _ (l.baseChangeCocharacter (AlgebraicClosure v.Completion))
        (Units.map φ.toMonoidHom ϖ₀) := by
    rw [Cocharacter.mapValue_pointsHom, Cocharacter.baseChangePointsMulEquiv_pointsHom]
  have h₄ := (Cocharacter.baseChangePointsMulEquiv_mem_parabolic_iff (S := AlgebraicClosure v.Completion) ψ _).mpr
    (Cocharacter.parabolic_le_comap φ h₀)
  have h₅ : j s = Cocharacter.limit _ (ψ.baseChangeCocharacter (AlgebraicClosure v.Completion)) ⟨_, h₄⟩ :=
    (congrArg _ (Cocharacter.mapValue_limit φ _)).trans (Cocharacter.baseChangePointsMulEquiv_limit ψ _)
  rw [h₅, ← hf l y hl hy hly (h₃ ▸ h₄)]
  exact congrArg _ (Subtype.ext h₃.symm)

end Functoriality
