/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Group.Points
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Coinvariants
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Quotient
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# Parabolic subgroups, unipotent radicals and Levi quotients

Let `G` be an affine algebraic group over a field `F`. The case of interest is a connected reductive group over a
global function field. This file defines the parabolic subgroups of `G` over `F`, their unipotent radicals and their
Levi quotients as algebraic groups over `F`. The points of these groups in `F`-algebras, with their topology and the
exact sequence `1 → N(A) → P(A) → M(A) → 1`, are the subject of `Functoriality.Group.ParabolicPoints`, and the adelic
points of `Functoriality.Group.ParabolicAdele`.

## The definition

A `ParabolicSubgroup G` is given by a cocharacter `λ : 𝔾ₘ → G` over `F`. It stands for the three subgroups

* `P = P(λ)`: the elements `g` for which `λ(t) g λ(t)⁻¹` has a limit for `t → 0`,
* `N = U(λ)`: the elements `g` for which this limit is `1`,
* `M = Z(λ)`: the elements `g` that commute with `λ`,

and for the projection `P → M`, `g ↦ lim λ(t) g λ(t)⁻¹`, which is the identity on `M` and has the kernel `N`; see [CGP],
§2.1. So the projection identifies `M` with the quotient `P / N`. Over a field, the parabolic subgroups of a connected
reductive group are exactly the groups `P(λ)`, and then `N` is the unipotent radical of `P` and `M` is a Levi subgroup;
see [Springer], 15.1.2, and [SGA3], Exposé XXVI.

The other possible choice is a closed subgroup that contains a Borel subgroup over the algebraic closure, which is
`TauCeti.HopfIdeal.IsParabolicOver`. The cocharacter is the better input for constant terms, cusp forms and induction,
because it gives `N`, `M` and the projection together, over `F` and compatibly with every extension of `F`. The
sequence `1 → N(A) → P(A) → M(A) → 1` is then exact, with a splitting, for every `F`-algebra `A` and not only for
fields.

As everywhere in the project, an algebraic group is given by its coordinate ring, a closed subgroup by the Hopf ideal
of the functions that vanish on it, and a homomorphism `H → K` by the arrow `K ⟶ H` between the coordinate rings. An
inclusion between closed subgroups is the reverse inclusion between their Hopf ideals.

## When two parabolic subgroups are the same

Different cocharacters may give the same subgroup `P`, for example `λ` and its positive multiples, or `λ` and its
conjugates by elements of `P(F)`. The cocharacter also fixes `M`, which `P` does not. So the equality `P = Q` in
`ParabolicSubgroup G` is an equality of cocharacters, and it is stronger than equality of subgroups. The relation
`P ≤ Q` is the inclusion of subgroups. This is only a preorder: `P` and `Q` are the same subgroup of `G` if `P ≤ Q` and
`Q ≤ P`, or equivalently if `P.ideal = Q.ideal` (`le_and_ge_iff_ideal_eq`), or if `P(A) = Q(A)` for all `F`-algebras `A`
(`ideal_eq_iff_points_eq`). The proper parabolic subgroups are those with `P < ⊤`.

For a statement about all parabolic subgroups, such as the vanishing of all constant terms, it does no harm that a
subgroup occurs many times. For sums over parabolic subgroups, and for finiteness statements, it does: there the type
to use is the quotient `Antisymmetrization (ParabolicSubgroup G) (· ≤ ·)`, in which every subgroup occurs once.

Let `P` and `Q` be the same subgroup. If `G` is smooth and the unipotent radicals of `M_P` and `M_Q` are trivial, then
`N_P = N_Q` (`unipotentIdeal_eq_of_ideal_eq`). If `N_P = N_Q`, then the groups `M_P` and `M_Q` are isomorphic,
compatibly with the projections (`leviIso`). In this sense `N` and the Levi quotient depend only on the subgroup `P`.

## What is not proved

The definition makes sense for every `G`, and the results of this file hold for every `G` with the hypotheses that they
state. The following facts explain the names for a connected reductive group `G`. They are not proved here, and TauCeti
does not have them for general `G`:

* `P(λ)` is parabolic in the sense of `TauCeti.HopfIdeal.IsParabolicOver`. What is proved for smooth `G` is that this
  holds if `P(λ)` contains some subgroup that is parabolic in this sense, for example a Borel subgroup
  (`isParabolicOver_of_le`).
* Every subgroup that is parabolic in this sense is of the form `P(λ)`.
* `M` is reductive. What is proved is that `M` is smooth and geometrically connected if `G` is smooth and connected.
* `N` is the unipotent radical of `P`. What is proved for smooth `G` is that `N` is smooth, geometrically connected,
  unipotent and normal in `P`, and that it is the unipotent radical exactly when the unipotent radical of `M` is
  trivial, for example when `M` is reductive (`unipotentRadical_ideal_eq_iff`, `unipotentRadical_ideal`).

The results of TauCeti in this direction for general reductive `G` are over algebraically closed fields of
characteristic zero, so they do not apply to function fields: the Borel subgroups that contain a split maximal torus `T`
are the groups `P(ψ)` for the regular cocharacters `ψ` of `T` (`TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic`), and
centralizers of linearly reductive subgroups are linearly reductive
(`TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.Centralizer`). For `G = GL_n` over any field, the first, the third
and the fourth fact are proved in `Functoriality.Group.ParabolicGL`, and the second one over algebraically closed
fields.

## References

* [Springer] T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser, 1998, §15.1.
* [SGA3] M. Demazure, A. Grothendieck, *Schémas en groupes*, Exposé XXVI.
* [CGP] B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, 2nd ed., Cambridge University Press, 2015, §2.1.
-/

@[expose] public section

open TauCeti CategoryTheory

namespace Functoriality

variable {F : Type} [Field F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}

/-- A **parabolic subgroup** of `G` over `F`, given by a cocharacter `λ` of `G` over `F`. As a subgroup of `G` it is the
group `P = P(λ)` of the elements `g` for which `λ(t) g λ(t)⁻¹` has a limit for `t → 0`. For connected reductive `G`
these are the parabolic subgroups of `G` in the usual sense; the module docstring says what is proved about this.

Two elements of `ParabolicSubgroup G` may be the same subgroup of `G`: this is the case if their Hopf ideals `ideal`
agree. An equality in `ParabolicSubgroup G` also means that the cocharacters agree, and so the Levi subgroups. -/
@[ext]
structure ParabolicSubgroup (G : FiniteTypeCommHopfAlgCat.{0, 0} F) where
  /-- The cocharacter `λ : 𝔾ₘ → G` over `F` with `P = P(λ)`, as a homomorphism of Hopf algebras from the coordinate
  ring of `G` to the Laurent polynomials. -/
  cocharacter : G.obj →ₐc[F] LaurentPolynomial F

namespace ParabolicSubgroup

variable (P Q : ParabolicSubgroup G)

/-! ### The groups `P`, `N` and `M` -/

/-- The Hopf ideal of `P`: the functions on `G` that vanish on `P = P(λ)`. -/
noncomputable abbrev ideal : HopfIdeal F G.obj := Cocharacter.parabolicDefiningHopfIdeal P.cocharacter

/-- The Hopf ideal of `N`: the functions on `G` that vanish on `N = U(λ)`. -/
noncomputable abbrev unipotentIdeal : HopfIdeal F G.obj := P.cocharacter.unipotentDefiningHopfIdeal

/-- The Hopf ideal of `M`: the functions on `G` that vanish on `M = Z(λ)`. -/
noncomputable abbrev leviIdeal : HopfIdeal F G.obj := Cocharacter.leviDefiningHopfIdeal P.cocharacter

/-- The parabolic subgroup `P` as an algebraic group. -/
noncomputable abbrev group : FiniteTypeCommHopfAlgCat.{0, 0} F := FiniteTypeCommHopfAlgCat.quotient G P.ideal

/-- The group `N = U(λ)` as an algebraic group. For connected reductive `G` it is the unipotent radical of `P`; see
`unipotentRadical_ideal_eq_iff` for what is proved about this. -/
noncomputable abbrev unipotent : FiniteTypeCommHopfAlgCat.{0, 0} F :=
  FiniteTypeCommHopfAlgCat.quotient G P.unipotentIdeal

/-- The Levi quotient `M` of `P` as an algebraic group. It is realized as the subgroup `Z(λ)` of `P`, which the
projection `P → P / N` maps isomorphically to the quotient (`isComplement_unipotentIdeal_leviIdeal`). -/
noncomputable abbrev levi : FiniteTypeCommHopfAlgCat.{0, 0} F := FiniteTypeCommHopfAlgCat.quotient G P.leviIdeal

/-- The group `N` is contained in `P`. -/
theorem ideal_le_unipotentIdeal : P.ideal ≤ P.unipotentIdeal :=
  P.cocharacter.parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal

/-- The group `M` is contained in `P`. -/
theorem ideal_le_leviIdeal : P.ideal ≤ P.leviIdeal :=
  Cocharacter.parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal P.cocharacter

/-- The closed immersion `P → G`. -/
noncomputable abbrev inclusion : G ⟶ P.group := FiniteTypeCommHopfAlgCat.mkQuotient G P.ideal

/-- The closed immersion `N → P`. -/
noncomputable abbrev unipotentInclusion : P.group ⟶ P.unipotent :=
  FiniteTypeCommHopfAlgCat.quotientMapOfLe G P.ideal_le_unipotentIdeal

/-- The closed immersion `M → P`. -/
noncomputable abbrev leviInclusion : P.group ⟶ P.levi :=
  FiniteTypeCommHopfAlgCat.quotientMapOfLe G P.ideal_le_leviIdeal

/-- The projection `P → M`, `g ↦ lim λ(t) g λ(t)⁻¹`, as a homomorphism of algebraic groups. -/
noncomputable def projection : P.levi ⟶ P.group :=
  ObjectProperty.homMk P.cocharacter.parabolicLimitToLeviCoordinateMap

/-- The closed immersion `M → P` is a section of the projection `P → M`. -/
@[simp]
theorem projection_comp_leviInclusion : P.projection ≫ P.leviInclusion = 𝟙 P.levi :=
  ObjectProperty.hom_ext _ P.cocharacter.parabolicLimitToLeviCoordinateMap_comp_quotientMapOfLe

/-- The kernel of the projection `P → M` is `N`. -/
theorem kernelHopfIdeal_projection :
    CommHopfAlgCat.kernelHopfIdeal P.projection.hom =
      P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj P.ideal).hom :=
  P.cocharacter.kernelHopfIdeal_parabolicLimitToLeviCoordinateMap

/-- The group `N` is normal in `P`. -/
theorem isNormal_unipotentIdeal :
    (P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj P.ideal).hom).IsNormal :=
  P.cocharacter.isNormal_unipotentDefiningHopfIdeal_map_parabolic

/-- **`M` is the quotient `P / N`**: restriction to `M` maps the functions on `P` that are invariant under `N`
bijectively onto the functions on `M`. -/
theorem isComplement_unipotentIdeal_leviIdeal :
    (P.unipotentIdeal.map (CommHopfAlgCat.mkQuotient G.obj P.ideal).hom).IsComplement
      (P.leviIdeal.map (CommHopfAlgCat.mkQuotient G.obj P.ideal).hom) :=
  P.cocharacter.isComplement_unipotentDefiningHopfIdeal_map_leviDefiningHopfIdeal_map_parabolic

/-! ### Smoothness and connectedness -/

/-- For smooth `G` the group `P` is smooth. -/
theorem smooth_group [Algebra.Smooth F G.obj] : Algebra.Smooth F P.group.obj :=
  inferInstance

/-- For smooth `G` the group `N` is smooth. -/
theorem smooth_unipotent [Algebra.Smooth F G.obj] : Algebra.Smooth F P.unipotent.obj :=
  inferInstance

/-- For smooth `G` the group `M` is smooth. -/
theorem smooth_levi [Algebra.Smooth F G.obj] : Algebra.Smooth F P.levi.obj :=
  inferInstance

/-- The group `N` is geometrically connected. -/
theorem geometricallyConnected_unipotent : geometricallyConnectedCommHopfAlgProperty F P.unipotent.obj :=
  Cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal P.cocharacter

/-- For smooth connected `G` the group `P` is geometrically connected. -/
theorem geometricallyConnected_group [Algebra.Smooth F G.obj] [ConnectedSpace (PrimeSpectrum G.obj)] :
    geometricallyConnectedCommHopfAlgProperty F P.group.obj :=
  P.cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal

/-- For smooth connected `G` the group `M` is geometrically connected. -/
theorem geometricallyConnected_levi [Algebra.Smooth F G.obj] [ConnectedSpace (PrimeSpectrum G.obj)] :
    geometricallyConnectedCommHopfAlgProperty F P.levi.obj :=
  P.cocharacter.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal

/-- For smooth `G` the group `N` is smooth and unipotent. -/
theorem smoothUnipotent_unipotent [Algebra.Smooth F G.obj] : smoothUnipotentCommHopfAlgProperty F P.unipotent :=
  P.cocharacter.smoothUnipotentCommHopfAlgProperty_quotient_unipotentDefiningHopfIdeal

/-- **When `N` is the unipotent radical of `P`.** For smooth `G`, the group `N` is the unipotent radical of `P` (over
`F`, that is, the largest smooth connected normal unipotent subgroup) exactly when the unipotent radical of `M` is
trivial. -/
theorem unipotentRadical_ideal_eq_iff [Algebra.Smooth F G.obj] :
    P.ideal.unipotentRadical = P.unipotentIdeal ↔
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal P.levi = HopfIdeal.augmentation F P.levi.obj := by
  refine Iff.trans ?_ P.cocharacter.unipotentRadicalDefiningIdeal_quotient_parabolicDefiningHopfIdeal_eq_iff
  rw [HopfIdeal.unipotentRadical_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (HopfIdeal.map_comapOfSurjective _ _ (CommHopfAlgCat.mkQuotient_surjective _ _)).symm.trans
      (congrArg (HopfIdeal.map · _) h)
  · exact (congrArg (HopfIdeal.comapOfSurjective · _ _) h).trans
      (HopfIdeal.comapOfSurjective_map_mkBialgHom P.ideal_le_unipotentIdeal)

/-- For smooth `G` and reductive `M`, the group `N` is the unipotent radical of `P`. -/
theorem unipotentRadical_ideal [Algebra.Smooth F G.obj] (hM : reductiveCommHopfAlgProperty F P.levi) :
    P.ideal.unipotentRadical = P.unipotentIdeal :=
  P.unipotentRadical_ideal_eq_iff.2 hM.unipotentRadicalDefiningIdeal_eq_augmentation

/-- **The group `N` depends only on `P`**, and not on the cocharacter: if `P` and `Q` are the same subgroup of the
smooth group `G` and the unipotent radicals of `M_P` and `M_Q` are trivial, then `N_P = N_Q`. -/
theorem unipotentIdeal_eq_of_ideal_eq [Algebra.Smooth F G.obj] {P Q : ParabolicSubgroup G}
    (hP : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal P.levi = HopfIdeal.augmentation F P.levi.obj)
    (hQ : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q.levi = HopfIdeal.augmentation F Q.levi.obj)
    (h : P.ideal = Q.ideal) : P.unipotentIdeal = Q.unipotentIdeal := by
  rw [← P.unipotentRadical_ideal_eq_iff.2 hP, ← Q.unipotentRadical_ideal_eq_iff.2 hQ, h]

/-- For smooth `G`, the group `P` is parabolic in the sense of `TauCeti.HopfIdeal.IsParabolicOver` if it contains a
subgroup with this property, for example a Borel subgroup of `G` over `F`. -/
theorem isParabolicOver_of_le [Algebra.Smooth F G.obj] {I : HopfIdeal F G.obj}
    (hI : HopfIdeal.IsParabolicOver F G.obj I) (h : P.ideal ≤ I) : HopfIdeal.IsParabolicOver F G.obj P.ideal :=
  hI.of_le h P.smooth_group

/-! ### Inclusions between parabolic subgroups, and the whole group -/

/-- Parabolic subgroups are ordered by inclusion of subgroups of `G`. This is only a preorder, since different
cocharacters may give the same subgroup. -/
instance : Preorder (ParabolicSubgroup G) where
  le P Q := Q.ideal ≤ P.ideal
  le_refl P := le_refl P.ideal
  le_trans _ _ _ h h' := le_trans h' h

/-- `P ≤ Q` means that `P` is contained in `Q` as a subgroup of `G`. -/
theorem le_def {P Q : ParabolicSubgroup G} : P ≤ Q ↔ Q.ideal ≤ P.ideal :=
  Iff.rfl

/-- `P` and `Q` are the same subgroup of `G` exactly when each of them is contained in the other. In terms of Mathlib,
this is the relation `AntisymmRel (· ≤ ·) P Q`. -/
theorem le_and_ge_iff_ideal_eq {P Q : ParabolicSubgroup G} : P ≤ Q ∧ Q ≤ P ↔ P.ideal = Q.ideal :=
  ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- The group `G` as a parabolic subgroup of itself, given by the trivial cocharacter. -/
noncomputable instance : Top (ParabolicSubgroup G) where
  top := ⟨trivialCocharacter F G.obj⟩

/-- The parabolic subgroup `G` is given by the trivial cocharacter. -/
@[simp]
theorem top_cocharacter : (⊤ : ParabolicSubgroup G).cocharacter = trivialCocharacter F G.obj :=
  rfl

/-- Every point commutes with the trivial cocharacter. -/
private theorem levi_trivialCocharacter (A : Type) [CommRing A] [Algebra F A] :
    Cocharacter.levi A (trivialCocharacter F G.obj) = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  simp [Cocharacter.mem_levi_iff, Cocharacter.genericPoint_eq_pointsHom, Cocharacter.pointsHom_trivialCocharacter]

/-- For the parabolic subgroup `G` the Levi quotient is `G`. -/
@[simp]
theorem leviIdeal_top : (⊤ : ParabolicSubgroup G).leviIdeal = ⊥ := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := G.obj) fun A ↦ ?_
  rw [CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact (Cocharacter.quotientPointsSubgroup_leviDefiningHopfIdeal _ A).trans (levi_trivialCocharacter A)

/-- The parabolic subgroup of the trivial cocharacter is `G`: no function vanishes on it except `0`. -/
@[simp]
theorem ideal_top : (⊤ : ParabolicSubgroup G).ideal = ⊥ :=
  le_bot_iff.1 ((ideal_le_leviIdeal ⊤).trans_eq leviIdeal_top)

/-- For the parabolic subgroup `G` the group `N` is trivial. -/
@[simp]
theorem unipotentIdeal_top : (⊤ : ParabolicSubgroup G).unipotentIdeal = HopfIdeal.augmentation F G.obj := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := G.obj) fun A ↦ Subgroup.ext fun g ↦ ?_
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_augmentation_iff, ← Subgroup.mem_bot,
    ← Cocharacter.unipotent_inf_levi (A := A) (l := trivialCocharacter F G.obj), levi_trivialCocharacter, inf_top_eq]
  exact SetLike.ext_iff.1 (BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal _) g

/-- Every parabolic subgroup is contained in `G`. -/
noncomputable instance : OrderTop (ParabolicSubgroup G) where
  le_top P := by
    rw [le_def, ideal_top]
    exact bot_le

/-- `P < ⊤` means that `P` is a proper subgroup of `G`. -/
theorem lt_top_iff_ideal_ne_bot : P < ⊤ ↔ P.ideal ≠ ⊥ := by
  rw [lt_iff_le_not_ge, le_def, le_def, ideal_top, le_bot_iff]
  exact and_iff_right bot_le

/-- For reductive `G`, a parabolic subgroup is proper exactly when `N` is not trivial. -/
theorem lt_top_iff_unipotentIdeal_ne (hG : reductiveCommHopfAlgProperty F G) :
    P < ⊤ ↔ P.unipotentIdeal ≠ HopfIdeal.augmentation F G.obj :=
  P.lt_top_iff_ideal_ne_bot.trans (hG.unipotentDefiningHopfIdeal_eq_augmentation_iff P.cocharacter).symm.not

/-- For reductive `G`, a parabolic subgroup is proper exactly when `M` is not `G`. -/
theorem lt_top_iff_leviIdeal_ne_bot (hG : reductiveCommHopfAlgProperty F G) : P < ⊤ ↔ P.leviIdeal ≠ ⊥ :=
  P.lt_top_iff_ideal_ne_bot.trans (hG.leviDefiningHopfIdeal_eq_bot_iff P.cocharacter).symm.not

/-! ### The opposite parabolic subgroup -/

/-- The parabolic subgroup opposite to `P` with respect to `M`: the one of the cocharacter `λ⁻¹`. -/
noncomputable def opposite : ParabolicSubgroup G where
  cocharacter := P.cocharacter.oppositeCocharacter

/-- The opposite parabolic subgroup is given by the inverse cocharacter. -/
@[simp]
theorem opposite_cocharacter : P.opposite.cocharacter = P.cocharacter.oppositeCocharacter :=
  rfl

/-- The parabolic subgroup opposite to the opposite of `P` is `P`. -/
@[simp]
theorem opposite_opposite : P.opposite.opposite = P :=
  ParabolicSubgroup.ext P.cocharacter.oppositeCocharacter_oppositeCocharacter

/-- A parabolic subgroup and its opposite have the same Levi subgroup. -/
theorem leviIdeal_opposite : P.opposite.leviIdeal = P.leviIdeal :=
  Cocharacter.leviDefiningHopfIdeal_oppositeCocharacter P.cocharacter

/-! ### Conjugation by rational points -/

-- Without `no_index` this instance is not found for groups with a coordinate algebra that unfolds, like `P.levi`.
/-- The group `G(F)` acts on the parabolic subgroups by conjugation: `g • P` is the subgroup `g P g⁻¹`, given by the
cocharacter `t ↦ g λ(t) g⁻¹`. -/
noncomputable instance : MulAction (no_index (Points G F)) (ParabolicSubgroup G) where
  smul g P := ⟨P.cocharacter.conjCocharacter g⟩
  one_smul P := ParabolicSubgroup.ext P.cocharacter.conjCocharacter_one
  mul_smul g g' P := ParabolicSubgroup.ext (P.cocharacter.conjCocharacter_conjCocharacter g' g).symm

/-- The cocharacter of `g P g⁻¹` is the conjugate of the cocharacter of `P`. -/
theorem smul_cocharacter (g : Points G F) : (g • P).cocharacter = P.cocharacter.conjCocharacter g :=
  rfl

/-- The parabolic subgroup `G` is fixed by conjugation. -/
@[simp]
theorem smul_top (g : Points G F) : g • (⊤ : ParabolicSubgroup G) = ⊤ :=
  ParabolicSubgroup.ext (BialgHom.conjCocharacter_trivialCocharacter g)

/-- The Hopf ideal of `g P g⁻¹` is the conjugate of the Hopf ideal of `P`. -/
theorem ideal_smul (g : Points G F) : (g • P).ideal = P.ideal.conjugate g :=
  P.cocharacter.parabolicDefiningHopfIdeal_conjCocharacter g

/-- The group `N` of `g P g⁻¹` is `g N g⁻¹`. -/
theorem unipotentIdeal_smul (g : Points G F) : (g • P).unipotentIdeal = P.unipotentIdeal.conjugate g :=
  P.cocharacter.unipotentDefiningHopfIdeal_conjCocharacter g

/-- The group `M` of `g P g⁻¹` is `g M g⁻¹`. -/
theorem leviIdeal_smul (g : Points G F) : (g • P).leviIdeal = P.leviIdeal.conjugate g :=
  P.cocharacter.leviDefiningHopfIdeal_conjCocharacter g

end ParabolicSubgroup

end Functoriality
