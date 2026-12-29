/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Local.ConjugateCocharacters
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.ScalarConjugation
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Points
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.SplitPoints
import TauCeti.Algebra.GroupWithZero.Units.Basic

/-!
# Cocharacters over the algebraic closure of a local field

Let `G` be a connected reductive group over a global field `F` with an absolute root datum `D`, and let `v` be a place.
The definition of the Satake parameter compares cocharacters of `G` over `F_v` with elements `y` of the cocharacter
lattice `Y` of `D`, over the algebraic closure of `F_v`. This file has the cocharacters that are defined over the
algebraic closure only (`GeometricCocharacter`).

* `LocalCocharacter.geometric`: the base change of a cocharacter over `F_v`.
* `GeometricCocharacter.eval`: the values, as points of `G`. They determine the cocharacter
  (`GeometricCocharacter.ext_eval`).
* `GeometricCocharacter.IsConjugateTo`: the cocharacter is conjugate to `y`. For a cocharacter over `F_v` this is
  `LocalCocharacter.IsConjugateTo` (`GeometricCocharacter.isConjugateTo_geometric_iff`). The relation does not change
  under the Weyl group (`GeometricCocharacter.IsConjugateTo.weylGroup_smul`).
* `GeometricCocharacter.IsConjugateTo.scalarConjCocharacter`: the action of the Galois group of `F_v` on the
  coefficients corresponds to the action of the Galois group of `F` on `Y` as a based root datum.

The torus of `D` has a point with prescribed values of the characters (`exists_forall_torusCharacterValue_eq`), because
it is diagonalizable over the algebraic closure of `F`.
-/

@[expose] public section

open CategoryTheory TauCeti TensorProduct WithConv
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {v : Place k F}
  {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y) (i : PlaceEmbedding v)

/-- Every homomorphism from the character lattice to the units of the algebraic closure of `F_v` is the evaluation of
characters at a point of the torus of `D`. -/
theorem exists_forall_torusCharacterValue_eq (f : Multiplicative X →* (AlgebraicClosure v.Completion)ˣ) :
    ∃ t : WithConv (CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion),
      ∀ χ : X, torusCharacterValue D i χ t = (f (Multiplicative.ofAdd χ) : AlgebraicClosure v.Completion) := by
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure v.Completion) := i.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure v.Completion) :=
    .of_algebraMap_eq fun a ↦ (i.commutes a).symm
  have hs : MultiplicativeType.SplitsOver F (AlgebraicClosure F) (CommHopfAlgCat.quotient G.obj D.torus) :=
    (D.isTorus.multiplicativeType F _).span_groupLike_algebraicClosure_eq_top
  let c : Multiplicative X ≃* CommHopfAlgCat.geometricCharacterGroup (CommHopfAlgCat.quotient G.obj D.torus) :=
    AddEquiv.toMultiplicativeLeft D.characterEquiv.toAddEquiv
  refine ⟨(MultiplicativeType.splitPointsMulEquiv _ hs).symm (f.comp c.symm.toMonoidHom), fun χ ↦ ?_⟩
  have h := MultiplicativeType.liftEquiv_splitPointsMulEquiv_symm_apply _ hs (f.comp c.symm.toMonoidHom)
    (c (Multiplicative.ofAdd χ))
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h
  rw [← h]
  have hl (t : CommHopfAlgCat.quotient G.obj D.torus →ₐ[F] AlgebraicClosure v.Completion) :
      (AlgHom.liftEquiv F (AlgebraicClosure F) (CommHopfAlgCat.quotient G.obj D.torus) _ t).restrictScalars F =
        Algebra.TensorProduct.lift i t (fun _ _ ↦ Commute.all _ _) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  exact (DFunLike.congr_fun (hl _) _).symm

variable (G v) in
/-- A cocharacter `𝔾ₘ → G` over the algebraic closure of `F_v`. -/
abbrev GeometricCocharacter : Type :=
  (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)).obj
    →ₐc[AlgebraicClosure v.Completion] LaurentPolynomial (AlgebraicClosure v.Completion)

variable (G v) in
/-- The points of `G` with values in the algebraic closure of `F_v` are the rational points of the group over this
field. -/
noncomputable def geometricPointsEquiv : Points G (AlgebraicClosure v.Completion) ≃*
    WithConv ((FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure v.Completion) (localGroup G v)).obj
      →ₐ[AlgebraicClosure v.Completion] AlgebraicClosure v.Completion) :=
  (AlgHom.baseChangePointsMulEquiv (K := v.Completion)).trans
    (AlgHom.baseChangePointsMulEquiv (K := AlgebraicClosure v.Completion))

/-- The base change to the algebraic closure of a cocharacter over `F_v`. -/
noncomputable def LocalCocharacter.geometric (l : LocalCocharacter G v) : GeometricCocharacter G v :=
  l.baseChangeCocharacter (AlgebraicClosure v.Completion)

/-- An inclusion `P(l') ⊆ P(l)` over `F_v` gives the inclusion over the algebraic closure. -/
theorem LocalCocharacter.parabolicDefiningHopfIdeal_geometric_mono {l l' : LocalCocharacter G v}
    (h : Cocharacter.parabolicDefiningHopfIdeal l ≤ Cocharacter.parabolicDefiningHopfIdeal l') :
    Cocharacter.parabolicDefiningHopfIdeal l.geometric ≤ Cocharacter.parabolicDefiningHopfIdeal l'.geometric := by
  rw [geometric, geometric, ← Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal,
    ← Cocharacter.baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  exact CommHopfAlgCat.baseChangeHopfIdeal_mono h

namespace GeometricCocharacter

/-- The value `λ(c)` of a cocharacter over the algebraic closure of `F_v`, as a point of `G`. -/
noncomputable def eval (l : GeometricCocharacter G v) :
    (AlgebraicClosure v.Completion)ˣ →* Points G (AlgebraicClosure v.Completion) :=
  (geometricPointsEquiv G v).symm.toMonoidHom.comp (Cocharacter.pointsHom _ l)

/-- The value of a cocharacter as a rational point of the group over the algebraic closure. -/
theorem geometricPointsEquiv_eval (l : GeometricCocharacter G v) (c : (AlgebraicClosure v.Completion)ˣ) :
    geometricPointsEquiv G v (l.eval c) = Cocharacter.pointsHom (AlgebraicClosure v.Completion) l c :=
  MulEquiv.apply_symm_apply _ _

/-- The base change of a cocharacter over `F_v` has the same values. -/
theorem eval_geometric (l : LocalCocharacter G v) (c : (AlgebraicClosure v.Completion)ˣ) :
    l.geometric.eval c = l.eval _ c := by
  refine (geometricPointsEquiv G v).injective ?_
  rw [geometricPointsEquiv_eval, LocalCocharacter.geometric, ← Cocharacter.baseChangePointsMulEquiv_pointsHom]
  exact congrArg _ (MulEquiv.apply_symm_apply _ _).symm

/-- A cocharacter over the algebraic closure of `F_v` is determined by its values. -/
theorem ext_eval {l l' : GeometricCocharacter G v} (h : ∀ c, l.eval c = l'.eval c) : l = l' :=
  BialgHom.eq_of_infinite_setOf_pointsHom_eq (A := AlgebraicClosure v.Completion)
    (FaithfulSMul.algebraMap_injective _ _) (Set.infinite_univ.mono fun c _ ↦
      (geometricPointsEquiv G v).symm.injective (h c))

/-- The cocharacter `λ` over the algebraic closure of `F_v` is conjugate to the cocharacter `y ∈ Y` of the torus of
`D`. -/
def IsConjugateTo (l : GeometricCocharacter G v) (y : Y) : Prop :=
  ∃ g : Points G (AlgebraicClosure v.Completion), ∀ c : (AlgebraicClosure v.Completion)ˣ,
    IsTorusCocharacterValue D i y c (g * l.eval c * g⁻¹)

/-- For a cocharacter over `F_v` this is the relation in the definition of the Satake parameter. -/
theorem isConjugateTo_geometric_iff (l : LocalCocharacter G v) (y : Y) :
    l.geometric.IsConjugateTo D i y ↔ l.IsConjugateTo D i y := by
  simp only [IsConjugateTo, LocalCocharacter.IsConjugateTo, eval_geometric]

variable {D i}

/-- The conjugacy class does not change under the Weyl group. -/
theorem IsConjugateTo.weylGroup_smul {l : GeometricCocharacter G v} {y : Y} (hl : l.IsConjugateTo D i y)
    {u : D.rootDatum.Aut} (hu : u ∈ D.rootDatum.weylGroup) :
    l.IsConjugateTo D i (RootPairing.Equiv.autFlip D.rootDatum u • y) := by
  obtain ⟨p, hp⟩ := hl
  obtain ⟨w, hw, h⟩ := exists_mem_absoluteWeylGroup D (inv_mem hu)
  obtain ⟨n, hn⟩ := exists_isTorusCocharacterValue_conj D i hw (y := y)
    (y' := RootPairing.Equiv.autFlip D.rootDatum u • y) fun χ χ' hχ ↦ by
      have : χ' = u⁻¹ • χ := D.characterEquiv.injective (Additive.toMul.injective (hχ.trans (h χ).symm))
      rw [this, ← toLinearMap_smul_autFlip_smul D u, smul_inv_smul]
  exact ⟨n * p, fun c ↦ by simpa only [mul_assoc, mul_inv_rev] using hn c _ (hp c)⟩

/-- An element of the Galois group of `F_v` moves the values of a cocharacter to those of the cocharacter with the
transformed coefficients. -/
theorem mapValue_eval (g : Field.absoluteGaloisGroup v.Completion) (l : GeometricCocharacter G v)
    (c : (AlgebraicClosure v.Completion)ˣ) :
    AlgHom.mapValue (H := G.obj) (galoisAlgHom g) (l.eval c) =
      eval (l.scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g))
        (Units.map (galoisAlgHom (F := F) g).toMonoidHom c) := by
  have h := BialgHom.mapValue_baseChangePointsMulEquiv_symm_pointsHom (Field.absoluteGaloisGroup.toAlgEquiv g) l
    (φ := (Field.absoluteGaloisGroup.toAlgEquiv g).toAlgHom) (fun _ ↦ rfl) c
  refine Eq.trans ?_ (congrArg (AlgHom.baseChangePointsMulEquiv (k := F) (K := v.Completion)).symm h)
  exact (AlgHom.baseChangePointsMulEquiv_symm_mapValue _ _).symm

/-- **The Galois action on conjugacy classes of cocharacters.** Let `s` be an element of the Galois group of `F` that is
the restriction of the element `g` of the one of `F_v` along the embedding `i`. If the cocharacter `λ` is conjugate to
`y`, then the cocharacter `g(λ)` is conjugate to `s • y`, for the action of the Galois group on the based root
datum. -/
theorem IsConjugateTo.scalarConjCocharacter {l : GeometricCocharacter G v} {y : Y} (hl : l.IsConjugateTo D i y)
    {g : Field.absoluteGaloisGroup v.Completion} {s : Field.absoluteGaloisGroup F}
    (h : ∀ x : AlgebraicClosure F, i (s • x) = g • i x) :
    IsConjugateTo D i (l.scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g))
      (RootPairing.dualGaloisAction D.galoisAction s • y) := by
  obtain ⟨p, hp⟩ := hl
  let i' : PlaceEmbedding v := i.comp (Field.absoluteGaloisGroup.toAlgEquiv s).toAlgHom
  have hi' (x : AlgebraicClosure F) : i' x = i (s • x) := rfl
  -- the transformed cocharacter is conjugate to `y` along the embedding `i'`
  have h₁ (c : (AlgebraicClosure v.Completion)ˣ) : IsTorusCocharacterValue D i' y c
      (AlgHom.mapValue (H := G.obj) (galoisAlgHom g) p *
        eval (l.scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g)) c *
          (AlgHom.mapValue (H := G.obj) (galoisAlgHom g) p)⁻¹) := by
    obtain ⟨c', rfl⟩ : ∃ c', Units.map (galoisAlgHom (F := F) g).toMonoidHom c' = c :=
      ⟨Units.map (galoisAlgHom (F := F) g⁻¹).toMonoidHom c, Units.ext (smul_inv_smul g _)⟩
    have := IsTorusCocharacterValue.map D (fun x ↦ (hi' x).trans (h x)) (hp c')
    rwa [map_mul, map_mul, map_inv, mapValue_eval] at this
  -- the action on characters is the action on the based root datum up to an element of the Weyl group
  obtain ⟨u, hu, hs⟩ := D.exists_weylGroup_mul_eq_galoisAction s
  have h₂ : IsConjugateTo D i (l.scalarConjCocharacter (Field.absoluteGaloisGroup.toAlgEquiv g))
      (RootPairing.Equiv.autFlip D.rootDatum (D.torusGaloisAction s) • y) :=
    ⟨_, fun c ↦ (IsTorusCocharacterValue.of_smul D hi' fun χ ↦ by
      have : D.weightAction s χ = D.torusGaloisAction s • χ :=
        D.characterEquiv.injective (by rw [D.characterEquiv_weightAction, D.characterEquiv_torusGaloisAction_smul])
      rw [this, toLinearMap_smul_autFlip_smul]).mp (h₁ c)⟩
  rw [RootPairing.dualGaloisAction_apply, ← hs, map_mul, mul_smul]
  exact h₂.weylGroup_smul hu

end GeometricCocharacter

end Functoriality
