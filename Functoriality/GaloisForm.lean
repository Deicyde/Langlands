/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Dual.GaloisForm
public import Functoriality.Statement
public import Functoriality.Weil.Decomposition
import Functoriality.Main

/-!
# The main theorem for L-groups formed with the Galois group

`Functoriality.Statement` states global Langlands functoriality with the Weil forms `Ĝ(ℂ) ⋊ W_F` of the L-groups. This
file states it for an L-homomorphism `r : Ĝ(ℂ) ⋊ Γ_F → Ĥ(ℂ) ⋊ Γ_F` between the Galois forms, and derives it from the
main theorem by restriction to the Weil group. Theorem 2.1 (page 4) of Jihao Liu, *Global Langlands functoriality over
function fields*, liuxiv:2612.0205v1, covers this form in the same way.

* `IsGaloisInertiaElement v σ`: the element `σ` of the Galois group belongs to an inertia group at the place `v`. The
  condition `IsUnramifiedAt` on the groups `G` and `H` can be stated with it (`isUnramifiedAt_iff_galois`).
* `IsGaloisSatakeParameterAt Gd π Φ x`: the element `x` of `Ĝ(ℂ) ⋊ Γ_F` belongs to the Satake parameter of `π` at a
  place, over the geometric Frobenius `Φ`.
* `r.goodPlaces π`: the set of places at which `G`, `H`, `r` and `π` are all unramified.
* `r.IsFunctorialLift P π π'`: the representation `π'` of `H(𝔸)` is a functorial lift of `π` along `r`.
* `langlands_functoriality_galoisForm`: every automorphic representation of `G(𝔸)` has a functorial lift along `r`.

These are the definitions of `Functoriality.Statement` with the Galois group in place of the Weil group. A geometric
Frobenius element belongs to the Weil group, and a Satake parameter over it is a class of elements of `Ĝ(ℂ) ⋊ W_F`. In
the Galois form the parameter is the image of this class in `Ĝ(ℂ) ⋊ Γ_F`, with the same components in `Ĝ(ℂ)`.

The good places and the functorial lifts for `r` are those for the restriction `r.toLHom k` of `r` to the Weil group
(`GaloisLHom.goodPlaces_toLHom`, `GaloisLHom.isFunctorialLift_toLHom_iff`). So the theorem for `r` is the main theorem
for `r.toLHom k`. In the same way `Functoriality.finite_compl_goodPlaces` says that all but finitely many places are
good, if `π` is automorphic.
-/

@[expose] public section

open TauCeti SemidirectProduct
open scoped PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F] {v : Place k F}

/-- An element of the absolute Galois group of `F` belongs to an **inertia group** at the place `v`: it is the
restriction of an element of the inertia group of `F_v`, along some embedding of the algebraic closures. -/
def IsGaloisInertiaElement (v : Place k F) (σ : Field.absoluteGaloisGroup F) : Prop :=
  ∃ i : PlaceEmbedding v, ∃ τ ∈ inertiaSubgroup v.Completion, decompositionHom i τ = σ

/-- The inertia groups act trivially on the algebraic closure of the constants. -/
private theorem constantAction_decompositionHom_eq_one (i : PlaceEmbedding v)
    {τ : Field.absoluteGaloisGroup v.Completion} (hτ : τ ∈ inertiaSubgroup v.Completion) :
    constantAction k F (decompositionHom i τ) = 1 := by
  ext x
  refine i.injective ?_
  have h : ((constantAction k F (decompositionHom i τ) x : algebraicClosure k (AlgebraicClosure F)) :
      AlgebraicClosure F) = decompositionHom i τ • (x : AlgebraicClosure F) :=
    AlgEquiv.restrictNormal_commutes _ _ x
  obtain ⟨r, hr, hx⟩ := exists_pow_natCard_residueField_pow_eq v x
  change i (constantAction k F (decompositionHom i τ) x : AlgebraicClosure F) = i (x : AlgebraicClosure F)
  rw [h, apply_decompositionHom_smul]
  exact mem_inertiaSubgroup_iff_pow_natCard_pow_eq_self.1 hτ (i x) r hr (by rw [← map_pow, hx])

/-- The elements of the inertia groups at `v` in the Galois group are the images of those in the Weil group. -/
theorem isGaloisInertiaElement_iff {σ : Field.absoluteGaloisGroup F} :
    IsGaloisInertiaElement v σ ↔ ∃ w : WeilGroup k F, IsInertiaElement v w ∧ WeilGroup.toGalois k F w = σ := by
  constructor
  · rintro ⟨i, τ, hτ, rfl⟩
    refine ⟨⟨(decompositionHom i τ, 1), constantAction_decompositionHom_eq_one i hτ⟩,
      ⟨i, ClassFieldTheory.inertiaToWeil _ ⟨τ, hτ⟩, ?_, fun x ↦ ?_⟩, rfl⟩
    · rw [← MonoidHom.mem_ker, ClassFieldTheory.ker_weilDegree]
      simpa using hτ
    · rw [ClassFieldTheory.weilToAbsolute_inertiaToWeil]
      exact apply_decompositionHom_smul i τ x
  · rintro ⟨w, ⟨i, w', hw', hi⟩, rfl⟩
    refine ⟨i, ClassFieldTheory.weilToAbsolute _ w', ?_, ?_⟩
    · simpa using (ClassFieldTheory.ker_weilDegree (K := v.Completion)).le (MonoidHom.mem_ker.2 hw')
    · exact AlgEquiv.ext fun x ↦ i.injective ((apply_decompositionHom_smul i _ x).trans (hi x).symm)

variable {G H : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y ι' X' Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData H ι' X' Y'} {Gd : DualGroup D} {Hd : DualGroup D'}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (Points G (Adele k F)) V} {π' : Representation ℂ (Points H (Adele k F)) V'}

/-- A group is unramified at `v` exactly when it has a Borel subgroup over `F_v` and the inertia groups at `v` in the
Galois group act trivially on its based root datum. -/
theorem isUnramifiedAt_iff_galois :
    IsUnramifiedAt D v ↔
      (∃ B : HopfIdeal v.Completion (localGroup G v).obj, B.IsBorelOver v.Completion (localGroup G v).obj) ∧
        ∀ σ, IsGaloisInertiaElement v σ → D.galoisAction σ = 1 := by
  have h : (∀ w, IsInertiaElement v w → D.galoisAction (WeilGroup.toGalois k F w) = 1) ↔
      ∀ σ, IsGaloisInertiaElement v σ → D.galoisAction σ = 1 := by
    simp [isGaloisInertiaElement_iff]
  exact ⟨fun hv ↦ ⟨hv.exists_isBorelOver, h.1 hv.galoisAction_eq_one⟩, fun hv ↦ ⟨hv.1, h.2 hv.2⟩⟩

/-- The element `x` of the L-group in its Galois form belongs to the **Satake parameter** of a local component of the
representation `π` of `G(𝔸)` at the place `v`, over the geometric Frobenius `Φ`: it is the image of an element of the
Weil form with this property. By `isGaloisSatakeParameterAt_iff` this is a condition on the component of `x` in `Ĝ(ℂ)`
for the elements `x` over the image of `Φ` in the Galois group. -/
def IsGaloisSatakeParameterAt (Gd : DualGroup D) (π : Representation ℂ (Points G (Adele k F)) V) {v : Place k F}
    (Φ : GeometricFrobenius v) (x : Gd.GaloisLGroup) : Prop :=
  ∃ y : Gd.LGroup k, IsSatakeParameterAt Gd π Φ y ∧ Gd.toGaloisLGroup k y = x

/-- A Satake parameter over `Φ` has the component `Φ` in the Weil group. -/
private theorem right_eq_of_isSatakeParameterAt {Φ : GeometricFrobenius v} {x : Gd.LGroup k}
    (hx : IsSatakeParameterAt Gd π Φ x) : x.right = Φ.element := by
  obtain ⟨_, _, _, _, -, hx⟩ := hx
  obtain ⟨_, _, _, -, -, -, ⟨g, rfl⟩, -⟩ := hx.exists_principalSeries
  simp

/-- A Satake parameter in the Galois form lies over the image of the geometric Frobenius `Φ` in the Galois group, and
its component in `Ĝ(ℂ)` is the component of a Satake parameter in the Weil form. -/
theorem isGaloisSatakeParameterAt_iff {Φ : GeometricFrobenius v} {x : Gd.GaloisLGroup} :
    IsGaloisSatakeParameterAt Gd π Φ x ↔
      x.right = WeilGroup.toGalois k F Φ.element ∧ IsSatakeParameterAt Gd π Φ ⟨x.left, Φ.element⟩ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Gd.toGaloisLGroup_left, Gd.toGaloisLGroup_right, ← right_eq_of_isSatakeParameterAt hy]
    exact ⟨rfl, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨_, hx, SemidirectProduct.ext (Gd.toGaloisLGroup_left k _) ((Gd.toGaloisLGroup_right k _).trans h.symm)⟩

/-- An element of the L-group in its Weil form belongs to a Satake parameter exactly when its image in the Galois form
does. -/
theorem isGaloisSatakeParameterAt_toGaloisLGroup {Φ : GeometricFrobenius v} {x : Gd.LGroup k} :
    IsGaloisSatakeParameterAt Gd π Φ (Gd.toGaloisLGroup k x) ↔ IsSatakeParameterAt Gd π Φ x :=
  ⟨fun ⟨_, hy, h⟩ ↦ Gd.toGaloisLGroup_injective k h ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

namespace GaloisLHom

/-- The **good places** of the functoriality problem for an L-homomorphism of the Galois form: the groups `G` and `H`
are unramified at `v`, the L-homomorphism is trivial on inertia at `v`, and `π` has a nonzero vector fixed by a
hyperspecial subgroup of `G(F_v)`. -/
structure IsGoodPlace (r : GaloisLHom Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V) (v : Place k F) :
    Prop where
  /-- The source group is unramified at `v`. -/
  source : IsUnramifiedAt D v
  /-- The target group is unramified at `v`. -/
  target : IsUnramifiedAt D' v
  /-- The L-homomorphism is unramified at `v`. -/
  lHom (σ : Field.absoluteGaloisGroup F) (hσ : IsGaloisInertiaElement v σ) : r.toMonoidHom (inr σ) = inr σ
  /-- The automorphic representation is unramified at `v`. -/
  exists_fixed : ∃ K : Subgroup (Points G v.Completion), IsHyperspecial G v K ∧
    ∃ x ≠ 0, ∀ g ∈ K, π (Points.ofLocal G v g) x = x

/-- The set of good places. -/
def goodPlaces (r : GaloisLHom Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V) : Set (Place k F) :=
  {v | r.IsGoodPlace π v}

/-- An L-homomorphism of the Galois form has the same good places as its restriction to the Weil group. -/
theorem goodPlaces_toLHom (r : GaloisLHom Gd Hd) (π : Representation ℂ (Points G (Adele k F)) V) :
    Functoriality.goodPlaces (r.toLHom k) π = r.goodPlaces π := by
  ext v
  have h : (∀ w, IsInertiaElement v w → (r.toLHom k).toMonoidHom (inr w) = inr w) ↔
      ∀ σ, IsGaloisInertiaElement v σ → r.toMonoidHom (inr σ) = inr σ := by
    simp [isGaloisInertiaElement_iff, toLHom_inr_eq_iff]
  exact ⟨fun hv ↦ ⟨hv.source, hv.target, h.1 hv.lHom, hv.exists_fixed⟩,
    fun hv ↦ ⟨hv.source, hv.target, h.2 hv.lHom, hv.exists_fixed⟩⟩

/-- The representation `π'` of `H(𝔸)` is a **functorial lift** of the representation `π` of `G(𝔸)` along the
L-homomorphism `r` of the Galois form, with full level at all good places. -/
structure IsFunctorialLift (P : PinnedForm k H) (r : GaloisLHom Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (π' : Representation ℂ (Points H (Adele k F)) V') : Prop where
  /-- The lift is automorphic, in particular irreducible. -/
  isAutomorphic : IsAutomorphic π'
  /-- The lift is admissible. -/
  isAdmissible : π'.IsAdmissible
  /-- The lift has a nonzero vector fixed by the standard hyperspecial subgroups at all good places together. -/
  exists_fixed : ∃ x ≠ 0, ∀ h ∈ P.level (r.goodPlaces π), π' h x = x
  /-- At a good place `π` has a Satake parameter. -/
  exists_parameter (v : Place k F) (hv : v ∈ r.goodPlaces π) (Φ : GeometricFrobenius v) :
    ∃ x, IsGaloisSatakeParameterAt Gd π Φ x
  /-- At a good place the Satake parameter of `π'` is the image of the Satake parameter of `π`. -/
  map_parameter (v : Place k F) (hv : v ∈ r.goodPlaces π) (Φ : GeometricFrobenius v) (x : Gd.GaloisLGroup)
    (hx : IsGaloisSatakeParameterAt Gd π Φ x) : IsGaloisSatakeParameterAt Hd π' Φ (r.toMonoidHom x)

/-- The functorial lifts along an L-homomorphism of the Galois form are those along its restriction to the Weil
group. -/
theorem isFunctorialLift_toLHom_iff {P : PinnedForm k H} {r : GaloisLHom Gd Hd} :
    Functoriality.IsFunctorialLift P (r.toLHom k) π π' ↔ r.IsFunctorialLift P π π' := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    rw [goodPlaces_toLHom] at h₃ h₄ h₅
    refine ⟨h₁, h₂, h₃, fun v hv Φ ↦ ?_, ?_⟩
    · obtain ⟨x, hx⟩ := h₄ v hv Φ
      exact ⟨_, x, hx, rfl⟩
    · rintro v hv Φ _ ⟨x, hx, rfl⟩
      exact ⟨_, h₅ v hv Φ x hx, r.toGaloisLGroup_toLHom k x⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    rw [← goodPlaces_toLHom] at h₃ h₄ h₅
    refine ⟨h₁, h₂, h₃, fun v hv Φ ↦ ?_, fun v hv Φ x hx ↦ ?_⟩
    · obtain ⟨_, x, hx, -⟩ := h₄ v hv Φ
      exact ⟨x, hx⟩
    · rw [← isGaloisSatakeParameterAt_toGaloisLGroup, toGaloisLGroup_toLHom]
      exact h₅ v hv Φ _ ⟨x, hx, rfl⟩

end GaloisLHom

/-- **Global Langlands functoriality over function fields, for L-groups formed with the Galois group.** Take two
connected reductive groups `G` and `H` over a global function field `F`, where `H` is quasi-split, an L-homomorphism
`r : Ĝ(ℂ) ⋊ Γ_F → Ĥ(ℂ) ⋊ Γ_F`, and an automorphic representation `π` of `G(𝔸)`. There is an automorphic representation
`π'` of `H(𝔸)` with a nonzero vector fixed by the standard hyperspecial subgroups at all good places, whose Satake
parameter at every good place is the image under `r` of the Satake parameter of `π`.

*Proof.* The restriction of `r` to the Weil group is an admissible L-homomorphism, since `r` sends the elements of the
Galois group to semisimple elements (`GaloisLHom.isSemisimple`). The main theorem gives a functorial lift along it. -/
theorem langlands_functoriality_galoisForm (P : PinnedForm k H) (r : GaloisLHom Gd Hd)
    (π : Representation ℂ (Points G (Adele k F)) V) (hπ : IsAutomorphic π) :
    ∃ (V' : Type) (_ : AddCommGroup V') (_ : Module ℂ V') (π' : Representation ℂ (Points H (Adele k F)) V'),
      r.IsFunctorialLift P π π' := by
  obtain ⟨V', _, _, π', h⟩ := langlands_functoriality P (r.toLHom k) π hπ
  exact ⟨V', _, _, π', GaloisLHom.isFunctorialLift_toLHom_iff.1 h⟩

end Functoriality
