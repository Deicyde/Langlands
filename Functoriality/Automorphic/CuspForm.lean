/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CentralCharacter
public import Functoriality.Automorphic.ConstantTerm
import Functoriality.Automorphic.Admissible
import Functoriality.Group.ParabolicOrder
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Noetherian
import TauCeti.RepresentationTheory.Irreducible

/-!
# Cusp forms and cuspidal representations

Let `G` be an algebraic group over the global function field `F`. The case of interest is a connected reductive group.

* `IsCuspForm φ`: the function `φ` is an automorphic form on `G(𝔸)`, and its constant terms along all proper parabolic
  subgroups of `G` over `F` vanish.
* `cuspForms k G` is the space of cusp forms, a subrepresentation of the functions on `G(𝔸)` with right translation. It
  is contained in the space of automorphic forms (`cuspForms_le_automorphicForms`).
* `IsCuspidal π`: the representation `π` of `G(𝔸)` is irreducible and isomorphic to a subrepresentation of
  `cuspForms k G`. For an irreducible `π` this means that there is a nonzero intertwining map from `π` to this space
  (`isCuspidal_iff_exists_ne_zero`). Cuspidal representations are automorphic (`IsCuspidal.isAutomorphic`).

An automorphic form generates an admissible representation of `G(𝔸)`, by the definition of Borel and Jacquet that the
project uses, and so does a cusp form. For connected reductive `G` this is automatic for smooth functions on
`G(F) \ G(𝔸)` that have a central character and whose constant terms along the proper parabolic subgroups vanish. The
reason is a theorem of Harder: the functions of this kind that are invariant under a given compact open subgroup vanish
outside of a set that is compact modulo `G(F)` and the centre and does not depend on the function. It is proved in
`Functoriality.Automorphic.CuspFormFinite` for groups that satisfy a condition of reduction theory. For `GL_n` the
condition holds, see `Functoriality.Automorphic.CuspFormFiniteGL`; for general `G` it is not proved yet.

## Which parabolic subgroups occur

An element `P` of `ParabolicSubgroup G` is a cocharacter, and `P < ⊤` says that its subgroup `P` is not the whole group
`G`. So each proper parabolic subgroup over `F` occurs in the definition of cusp forms, and it occurs for many
cocharacters. This makes no difference, because the constant term depends only on the group `N`
(`ParabolicSubgroup.constantTerm_congr`).

Fewer parabolic subgroups are enough to test whether an automorphic form is a cusp form. One may pass to conjugates by
elements of `G(F)`, and if `N_P ⊆ N_Q`, then the constant term along `Q` vanishes if the one along `P` does
(`isCuspForm_iff_forall_mem`). So it is enough to test the proper parabolic subgroups `P` whose group `N` is minimal
(`isCuspForm_iff_forall_maximalFor`). For connected reductive `G` these are the maximal proper parabolic subgroups. The
criterion with maximal parabolic subgroups is `isCuspForm_iff_forall_maximal`; it has two properties of parabolic
subgroups of reductive groups as hypotheses. For connected reductive `G` they always hold, and the criterion for these
groups is `isCuspForm_iff_forall_maximal_of_reductive` in `Functoriality.Automorphic.CuspFormReductive`. For `GL_n` it
is enough to test the groups of block upper triangular matrices with two diagonal blocks:
`isCuspForm_generalLinear_iff` in `Functoriality.Automorphic.CuspFormGL`.

The definition makes sense for every algebraic group `G`, but it is only the right one for reductive groups. For other
groups it may happen that `P` is a proper subgroup with trivial `N`. Then the constant term along `P` is `φ`, and `0` is
the only cusp form. For reductive `G` the group `N` of a proper parabolic subgroup is not trivial
(`ParabolicSubgroup.lt_top_iff_unipotentIdeal_ne`).

If `G` has no proper parabolic subgroups, then all automorphic forms are cusp forms (`cuspForms_eq_automorphicForms`).
This applies to commutative groups, for example to tori (`cuspForms_eq_automorphicForms_of_isCocomm`). For them also all
automorphic representations are cuspidal (`isCuspidal_iff_isAutomorphic_of_isCocomm`).

## Admissibility and the central character

Some authors ask in the definition of a cuspidal representation also that it is admissible, and that the centre acts
through a character on the cusp forms in question. Both conditions hold automatically: cuspidal representations are
admissible (`IsCuspidal.isAdmissible`), and by Schur's lemma they have a central character
(`IsCuspidal.exists_equiv_hasCentralCharacter`). So this is the same notion
(`isCuspidal_iff_exists_hasCentralCharacter`).

## References

* A. Borel, H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure Math. 33 (1979),
  Part 1, §§4–5.
* G. Harder, *Chevalley groups over function fields and automorphic forms*, Ann. of Math. 100 (1974), 249–306.
* C. Mœglin, J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge University Press, 1995, §I.2.
-/

@[expose] public section

open Representation TauCeti
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {φ ψ : Points G (Adele k F) → ℂ}

/-! ### Constant terms of automorphic forms -/

/-- Automorphic forms are locally constant. -/
theorem IsAutomorphicForm.isLocallyConstant (hφ : IsAutomorphicForm φ) : IsLocallyConstant φ :=
  isLocallyConstant_of_mem_smoothVectors hφ.mem_smoothVectors

/-- The constant term is additive on automorphic forms. -/
theorem IsAutomorphicForm.constantTerm_add (hφ : IsAutomorphicForm φ) (hψ : IsAutomorphicForm ψ)
    (P : ParabolicSubgroup G) : P.constantTerm (φ + ψ) = P.constantTerm φ + P.constantTerm ψ :=
  ParabolicSubgroup.constantTerm_add (fun γ _ ↦ hφ.left_invariant γ) (fun γ _ ↦ hψ.left_invariant γ)
    hφ.isLocallyConstant.continuous hψ.isLocallyConstant.continuous

/-- The constant term of a multiple of an automorphic form. -/
theorem IsAutomorphicForm.constantTerm_smul (hφ : IsAutomorphicForm φ) (c : ℂ) (P : ParabolicSubgroup G) :
    P.constantTerm (c • φ) = c • P.constantTerm φ :=
  ParabolicSubgroup.constantTerm_smul (fun γ _ ↦ hφ.left_invariant γ) c

/-! ### Cusp forms -/

/-- A **cusp form** on `G(𝔸)` is an automorphic form whose constant terms along all proper parabolic subgroups of `G`
over `F` vanish. -/
structure IsCuspForm (φ : Points G (Adele k F) → ℂ) : Prop extends IsAutomorphicForm φ where
  /-- The constant terms along the proper parabolic subgroups vanish. -/
  constantTerm_eq_zero (P : ParabolicSubgroup G) (hP : P < ⊤) : P.constantTerm φ = 0

/-- The zero function is a cusp form. -/
theorem isCuspForm_zero : IsCuspForm (0 : Points G (Adele k F) → ℂ) :=
  ⟨isAutomorphicForm_const 0, fun P _ ↦ P.constantTerm_zero⟩

/-- The sum of two cusp forms is a cusp form. -/
theorem IsCuspForm.add (hφ : IsCuspForm φ) (hψ : IsCuspForm ψ) : IsCuspForm (φ + ψ) :=
  ⟨hφ.toIsAutomorphicForm.add hψ.toIsAutomorphicForm, fun P hP ↦ by
    rw [hφ.toIsAutomorphicForm.constantTerm_add hψ.toIsAutomorphicForm, hφ.constantTerm_eq_zero P hP,
      hψ.constantTerm_eq_zero P hP, add_zero]⟩

/-- A multiple of a cusp form is a cusp form. -/
theorem IsCuspForm.smul (c : ℂ) (hφ : IsCuspForm φ) : IsCuspForm (c • φ) :=
  ⟨hφ.toIsAutomorphicForm.smul c, fun P hP ↦ by
    rw [hφ.toIsAutomorphicForm.constantTerm_smul, hφ.constantTerm_eq_zero P hP, smul_zero]⟩

/-- A right translate of a cusp form is a cusp form. -/
theorem IsCuspForm.comp_mul_right (hφ : IsCuspForm φ) (g : Points G (Adele k F)) : IsCuspForm fun x ↦ φ (x * g) :=
  ⟨hφ.toIsAutomorphicForm.comp_mul_right g, fun P hP ↦ by
    refine (P.constantTerm_rightTranslation φ g).trans ?_
    rw [hφ.constantTerm_eq_zero P hP, map_zero]⟩

variable (k G) in
/-- The **space of cusp forms**, as a representation of `G(𝔸)` by right translation. -/
def cuspForms : Subrepresentation (rightTranslation (Points G (Adele k F))) where
  toSubmodule :=
    { carrier := {φ | IsCuspForm φ}
      zero_mem' := isCuspForm_zero
      add_mem' := .add
      smul_mem' := fun c _ ↦ .smul c }
  apply_mem_toSubmodule g _ hφ := hφ.comp_mul_right g

/-- The elements of the space of cusp forms are the cusp forms. -/
@[simp]
theorem mem_cuspForms : φ ∈ cuspForms k G ↔ IsCuspForm φ := .rfl

variable (k G) in
/-- **The space of cusp forms is contained in the space of automorphic forms.** -/
theorem cuspForms_le_automorphicForms : cuspForms k G ≤ automorphicForms k G :=
  fun _ hφ ↦ hφ.toIsAutomorphicForm

/-- **It is enough to test some of the parabolic subgroups.** Let `S` be a set of proper parabolic subgroups such that
for every proper parabolic subgroup `Q` there are `P ∈ S` and `γ ∈ G(F)` for which the group `N` of `γ P γ⁻¹` is
contained in the group `N` of `Q`. Then an automorphic form is a cusp form as soon as its constant terms along the
elements of `S` vanish. -/
theorem isCuspForm_iff_forall_mem {S : Set (ParabolicSubgroup G)} (hS : ∀ P ∈ S, P < ⊤)
    (h : ∀ Q : ParabolicSubgroup G, Q < ⊤ → ∃ P ∈ S, ∃ γ : Points G F, Q.unipotentIdeal ≤ (γ • P).unipotentIdeal) :
    IsCuspForm φ ↔ IsAutomorphicForm φ ∧ ∀ P ∈ S, P.constantTerm φ = 0 := by
  refine ⟨fun hφ ↦ ⟨hφ.toIsAutomorphicForm, fun P hP ↦ hφ.constantTerm_eq_zero P (hS P hP)⟩, fun ⟨hφ, h0⟩ ↦
    ⟨hφ, fun Q hQ ↦ ?_⟩⟩
  obtain ⟨P, hP, γ, hγ⟩ := h Q hQ
  refine ParabolicSubgroup.constantTerm_eq_zero_of_le (ParabolicSubgroup.unipotentPoints_le_unipotentPoints hγ _)
    (fun γ _ ↦ hφ.left_invariant γ) hφ.isLocallyConstant.continuous (funext fun g ↦ ?_)
  rw [← mul_inv_cancel_left (Points.rational k G γ) g,
    ParabolicSubgroup.constantTerm_smul_apply γ (hφ.left_invariant γ), h0 P hP]
  rfl

/-- For every proper parabolic subgroup `Q` there is a proper parabolic subgroup `P` with `N_P ⊆ N_Q` for which `N_P` is
minimal, that is, for which the Hopf ideal of `N_P` is maximal. -/
theorem ParabolicSubgroup.exists_maximalFor_unipotentIdeal {Q : ParabolicSubgroup G} (hQ : Q < ⊤) :
    ∃ P : ParabolicSubgroup G, MaximalFor (· < ⊤) unipotentIdeal P ∧ Q.unipotentIdeal ≤ P.unipotentIdeal := by
  have : IsNoetherianRing G.obj := Algebra.FiniteType.isNoetherianRing F G.obj
  obtain ⟨P, ⟨hP, hQP⟩, h⟩ := exists_maximalFor_of_wellFoundedGT
    (fun P : ParabolicSubgroup G ↦ P < ⊤ ∧ Q.unipotentIdeal ≤ P.unipotentIdeal) unipotentIdeal ⟨Q, hQ, le_rfl⟩
  exact ⟨P, ⟨hP, fun P' hP' hle ↦ h ⟨hP', hQP.trans hle⟩ hle⟩, hQP⟩

/-- **It is enough to test the proper parabolic subgroups whose group `N` is minimal.** An inclusion of the groups `N`
is the reverse inclusion of their Hopf ideals. -/
theorem isCuspForm_iff_forall_maximalFor : IsCuspForm φ ↔ IsAutomorphicForm φ ∧
    ∀ P : ParabolicSubgroup G, MaximalFor (· < ⊤) ParabolicSubgroup.unipotentIdeal P → P.constantTerm φ = 0 :=
  isCuspForm_iff_forall_mem (S := {P | MaximalFor (· < ⊤) ParabolicSubgroup.unipotentIdeal P}) (fun _ hP ↦ hP.1)
    fun _ hQ ↦ let ⟨P, hP, hQP⟩ := ParabolicSubgroup.exists_maximalFor_unipotentIdeal hQ
      ⟨P, hP, 1, by rwa [one_smul]⟩

/-- **It is enough to test the maximal proper parabolic subgroups**, if `G` is smooth and connected and if all parabolic
subgroups `Q` of `G` have the following two properties of parabolic subgroups of reductive groups: `Q` contains a Borel
subgroup over the algebraic closure of `F`, and the unipotent radical of its Levi quotient is trivial. Both hold if `G`
is connected and reductive, see `isCuspForm_iff_forall_maximal_of_reductive`. -/
theorem isCuspForm_iff_forall_maximal [Algebra.Smooth F G.obj] [ConnectedSpace (PrimeSpectrum G.obj)]
    (hG : ∀ Q : ParabolicSubgroup G, HopfIdeal.IsParabolicOver F G.obj Q.ideal)
    (hM : ∀ Q : ParabolicSubgroup G,
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal Q.levi = HopfIdeal.augmentation F Q.levi.obj) :
    IsCuspForm φ ↔ IsAutomorphicForm φ ∧
      ∀ P : ParabolicSubgroup G, Maximal (· < ⊤) P → P.constantTerm φ = 0 :=
  isCuspForm_iff_forall_mem (S := {P | Maximal (· < ⊤) P}) (fun _ hP ↦ hP.1) fun Q hQ ↦
    let ⟨P, hQP, hP⟩ := ParabolicSubgroup.exists_le_maximal hQ
    ⟨P, hP, 1, by
      rw [one_smul]
      exact ParabolicSubgroup.unipotentIdeal_le_of_le (hG Q) (hM Q) hQP⟩

/-- If `G` has a proper parabolic subgroup, then a nonzero constant function is not a cusp form. -/
theorem not_isCuspForm_const {P : ParabolicSubgroup G} (hP : P < ⊤) {c : ℂ} (hc : c ≠ 0) :
    ¬ IsCuspForm fun _ : Points G (Adele k F) ↦ c :=
  fun h ↦ hc ((congrFun (P.constantTerm_const c) 1).symm.trans (congrFun (h.constantTerm_eq_zero P hP) 1))

/-! ### Groups without proper parabolic subgroups -/

/-- If `G` has no proper parabolic subgroups, then all automorphic forms are cusp forms. -/
theorem cuspForms_eq_automorphicForms (h : ∀ P : ParabolicSubgroup G, ¬ P < ⊤) :
    cuspForms k G = automorphicForms k G :=
  le_antisymm (cuspForms_le_automorphicForms k G) fun _ hφ ↦ ⟨hφ, fun P hP ↦ (h P hP).elim⟩

/-- A commutative group has no proper parabolic subgroups. -/
theorem ParabolicSubgroup.not_lt_top_of_isCocomm [Coalgebra.IsCocomm F G.obj] (P : ParabolicSubgroup G) : ¬ P < ⊤ := by
  rw [P.lt_top_iff_ideal_ne_bot, not_not]
  exact P.cocharacter.parabolicDefiningHopfIdeal_eq_bot

variable (k G) in
/-- **For a commutative group, for example a torus, all automorphic forms are cusp forms.** -/
theorem cuspForms_eq_automorphicForms_of_isCocomm [Coalgebra.IsCocomm F G.obj] :
    cuspForms k G = automorphicForms k G :=
  cuspForms_eq_automorphicForms fun P ↦ P.not_lt_top_of_isCocomm

/-! ### Cuspidal representations -/

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (Points G (Adele k F)) V} {σ : Representation ℂ (Points G (Adele k F)) W}

/-- A **cuspidal representation** of `G(𝔸)` is an irreducible representation that is isomorphic to a subrepresentation
of the space of cusp forms. -/
structure IsCuspidal (π : Representation ℂ (Points G (Adele k F)) V) : Prop where
  /-- Cuspidal representations are irreducible. -/
  irreducible : π.IsIrreducible
  /-- The representation is isomorphic to a space of cusp forms. -/
  exists_equiv : ∃ S ≤ cuspForms k G, Nonempty (S.toRepresentation.Equiv π)

/-- An irreducible subrepresentation of the space of cusp forms is cuspidal. -/
theorem isCuspidal_toRepresentation {S : Subrepresentation (rightTranslation (Points G (Adele k F)))}
    (hS : S ≤ cuspForms k G) (h : S.toRepresentation.IsIrreducible) : IsCuspidal S.toRepresentation :=
  ⟨h, S, hS, ⟨.refl _⟩⟩

/-- A representation that is isomorphic to a cuspidal one is cuspidal. -/
theorem IsCuspidal.of_equiv (hπ : IsCuspidal π) (e : π.Equiv σ) : IsCuspidal σ :=
  let ⟨S, hS, ⟨f⟩⟩ := hπ.exists_equiv
  ⟨e.isIrreducible hπ.irreducible, S, hS, ⟨f.trans e⟩⟩

/-- An irreducible representation is cuspidal if it has a nonzero intertwining map to the functions on `G(𝔸)` whose
values are cusp forms. -/
theorem IsCuspidal.of_ne_zero (hπ : π.IsIrreducible) {f : π.IntertwiningMap (rightTranslation _)} (hf : f ≠ 0)
    (h : ∀ v, IsCuspForm (f v)) : IsCuspidal π := by
  -- `f` is injective, so `π` is isomorphic to its image
  refine ⟨hπ, f.range, ?_, ⟨(f.equivOfRange ((IsIrreducible.injective_or_eq_zero f).resolve_right hf) rfl).symm⟩⟩
  rintro _ ⟨v, rfl⟩
  exact h v

/-- **Cuspidal representations are automorphic.** -/
theorem IsCuspidal.isAutomorphic (hπ : IsCuspidal π) : IsAutomorphic π :=
  let ⟨S, hS, ⟨e⟩⟩ := hπ.exists_equiv
  ⟨hπ.irreducible, S, fun _ hφ ↦ (hS hφ).toIsAutomorphicForm, e.toIntertwiningMap, e.surjective⟩

/-- **Cuspidal representations are admissible.** -/
theorem IsCuspidal.isAdmissible (hπ : IsCuspidal π) : π.IsAdmissible :=
  hπ.isAutomorphic.isAdmissible

/-- **Cuspidal representations are the irreducible representations with a nonzero intertwining map to the space of cusp
forms.** -/
theorem isCuspidal_iff_exists_ne_zero :
    IsCuspidal π ↔ π.IsIrreducible ∧ ∃ f : π.IntertwiningMap (cuspForms k G).toRepresentation, f ≠ 0 := by
  refine ⟨fun hπ ↦ ⟨hπ.irreducible, ?_⟩, fun ⟨hπ, f, hf⟩ ↦ ?_⟩
  · obtain ⟨S, hS, ⟨e⟩⟩ := hπ.exists_equiv
    have := hπ.isAutomorphic.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨(S.subtype.comp e.symm.toIntertwiningMap).codRestrict _ fun w ↦ ?_, fun h ↦ hv ?_⟩
    · simpa using hS (e.symm w).2
    · have := congrArg Subtype.val (DFunLike.congr_fun h v)
      simpa using this
  · have h (v : V) : ((cuspForms k G).subtype.comp f) v = f v := by simp
    refine .of_ne_zero hπ (fun h0 ↦ hf (DFunLike.ext _ _ fun v ↦ Subtype.ext ?_)) fun v ↦ (h v).symm ▸ (f v).2
    rw [← h, h0]
    rfl

/-- **The cusp forms in a cuspidal representation have a central character**: a cuspidal representation is isomorphic to
a space of cusp forms on which the centre of `G(𝔸)` acts through the central character of the representation. -/
theorem IsCuspidal.exists_equiv_hasCentralCharacter (hπ : IsCuspidal π) : ∃ S ≤ cuspForms k G,
    (∀ φ ∈ S, HasCentralCharacter (Subgroup.center (Points G (Adele k F))) hπ.isAutomorphic.centralCharacter φ) ∧
      Nonempty (S.toRepresentation.Equiv π) := by
  obtain ⟨S, hS, ⟨e⟩⟩ := hπ.exists_equiv
  refine ⟨S, hS, fun φ hφ ↦ ?_, ⟨e⟩⟩
  simpa using hπ.isAutomorphic.hasCentralCharacter (S.subtype.comp e.symm.toIntertwiningMap) (e ⟨φ, hφ⟩)

/-- **Admissibility and the central character are automatic**: the cuspidal representations are the irreducible
admissible representations that are isomorphic to a space of cusp forms on which the centre of `G(𝔸)` acts through a
smooth character. -/
theorem isCuspidal_iff_exists_hasCentralCharacter : IsCuspidal π ↔ π.IsIrreducible ∧ π.IsAdmissible ∧
    ∃ ω : Subgroup.center (Points G (Adele k F)) →* ℂˣ, IsSmoothCharacter ω ∧ ∃ S ≤ cuspForms k G,
      (∀ φ ∈ S, HasCentralCharacter (Subgroup.center (Points G (Adele k F))) ω φ) ∧
        Nonempty (S.toRepresentation.Equiv π) :=
  ⟨fun h ↦ ⟨h.irreducible, h.isAdmissible, _, h.isAutomorphic.isSmoothCharacter_centralCharacter,
    h.exists_equiv_hasCentralCharacter⟩, fun ⟨h, _, _, _, S, hS, _, e⟩ ↦ ⟨h, S, hS, e⟩⟩

/-- **For a commutative group, for example a torus, the cuspidal representations are the automorphic representations.**
So the one-dimensional representations through the characters in `isAutomorphic_ofLinearCharacter` are cuspidal. -/
theorem isCuspidal_iff_isAutomorphic_of_isCocomm [Coalgebra.IsCocomm F G.obj] : IsCuspidal π ↔ IsAutomorphic π := by
  refine ⟨IsCuspidal.isAutomorphic, fun hπ ↦ ?_⟩
  -- the elements of `G(F)` are central, so they act trivially on `π`, and every linear form is invariant under them
  have h (γ : Points G F) (v : V) : π (Points.rational k G γ) v = v :=
    hπ.apply_rational_eq_self (Subgroup.mem_center_iff.2 fun g ↦ mul_comm g _) v
  have := hπ.nontrivial
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : Module.Dual ℂ V)
  -- so the matrix coefficients of a nonzero linear form are automorphic forms, and hence cusp forms
  refine .of_ne_zero hπ.irreducible (f := ⟨LinearMap.pi fun x ↦ ℓ ∘ₗ π x, fun g ↦ by ext; simp⟩)
    (fun h0 ↦ hℓ (LinearMap.ext fun v ↦ by simpa using congrFun (DFunLike.congr_fun h0 v) 1)) fun v ↦ ?_
  have hv : π.matrixCoefficient ℓ v = fun x ↦ ℓ (π x v) := funext fun _ ↦ matrixCoefficient_apply ..
  have := isAutomorphicForm_matrixCoefficient hπ.isAdmissible (ℓ := ℓ) (fun γ v ↦ by rw [h]) v
  rwa [hv, ← mem_automorphicForms, ← cuspForms_eq_automorphicForms_of_isCocomm] at this

end Functoriality
