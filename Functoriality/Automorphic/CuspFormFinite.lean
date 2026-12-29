/-
Copyright (c) 2026 The Langlands contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Functoriality.Automorphic.CuspForm
public import Functoriality.Group.ReductionTheory
public import Mathlib.Algebra.MonoidAlgebra.Module
public import TauCeti.RepresentationTheory.Admissible
public import TauCeti.RepresentationTheory.GFinite
import Functoriality.Group.ParabolicOrder
import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Harder's finiteness theorem for cusp forms

Let `G` be an algebraic group over the global function field `F`, and let `A` be a subgroup of the centre of `G(𝔸)`.
Assume that `G` has reduction theory modulo `A` (`HasReductionTheory`, in `Functoriality.Group.ReductionTheory`). This
means that for every open subgroup `K` of `G(𝔸)` there is a compact set `C` such that every element of `G(𝔸)` lies in
`G(F) A C` or is near a cusp for `K`. This file deduces that cusp forms of a given level have their support in finitely
many double cosets modulo `A`, and that they form a space of finite dimension if also the action of `A` is given.

## The results

Let `φ` be a smooth function on `G(F) \ G(𝔸)` whose constant terms along all proper parabolic subgroups vanish. These
functions are the space `cuspidalFunctions k G`. If `φ` is invariant under `K`, then near a cusp `φ(g)` is a constant
term of `φ`, and so it is `0`. Therefore `φ` vanishes outside of `G(F) A C`
(`HasReductionTheory.exists_isCompact_support`). The set `C` is covered by finitely many cosets of `K`, so the support
of `φ` lies in finitely many double cosets of `G(F) A` and `K`, which do not depend on `φ`
(`HasReductionTheory.exists_finset_support`), and `φ` is determined by its restrictions to finitely many cosets of `A`.

This gives **Harder's finiteness theorem** (`HasReductionTheory.exists_forall_rank_inf_invariants_le`): the functions
`φ` as above that are invariant under `K` and killed by a given ideal `I` of finite codimension in the group algebra
`ℂ[A]` form a space of finite dimension. The dimension is at most `N d`, where `d` is the codimension of `I` and `N`
depends only on `K`. If `I` is the kernel of a character of `ℂ[A]`, then these functions are the cusp forms of level `K`
on which `A` acts by this character (`HasReductionTheory.finiteDimensional_cuspFormsOfCharacter_inf_invariants`).

A function is killed by some ideal of finite codimension if and only if it is finite under `A` (`IsFiniteUnder`,
`isGFinite_iff_exists_ideal`). As a consequence, the smooth functions on `G(F) \ G(𝔸)` that are finite under `A` and
whose constant terms vanish are automorphic forms, and hence cusp forms (`HasReductionTheory.isCuspForm_iff`). So the
admissibility in the definition of automorphic forms is automatic for them. The finiteness under `A` is automatic, too,
if a central subgroup that contains `A` acts by a character (`HasReductionTheory.mem_cuspFormsOfCharacter_iff`).

The finiteness under `A` cannot be omitted. For example, let `φ` be a cusp form on `GL_n(𝔸)` that is not `0`, with
`n ≥ 1`, and let `d(g)` be the degree of the determinant of `g`. The products of `φ` with all functions of `d` are
smooth and invariant under `GL_n(F)`, and their constant terms vanish. They span a space of infinite dimension, and they
are all invariant under the same compact open subgroup. The products of `φ` with the powers of `d` are even cusp forms,
so the space `cuspForms k G` is not admissible in general. But the space `cuspFormsOfCharacter` of the cusp forms with a
given character of `A` is admissible (`HasReductionTheory.isAdmissible_cuspFormsOfCharacter`). Every cuspidal
representation embeds into such a space (`IsCuspidal.exists_injective_cuspFormsOfCharacter`), and every irreducible
representation occurs in the space of all cusp forms with finite multiplicity
(`HasReductionTheory.hasFiniteMultiplicities_cuspForms`).

## The whole proof for `GL_n`

For `GL_n` these results hold without any hypothesis, and the cusp forms with a given central character are a direct sum
of irreducible cuspidal representations. The proof has the following steps. The first three are reduction theory.

1. **Lattices in the ring of adeles** (`Functoriality.FunctionField.AdeleLattice`). Let `Ô` be the ring of the integral
   adeles. Every idele `t` gives a compact open subgroup `t Ô` of `𝔸`. By the Riemann-Roch theorem `𝔸 = F + t Ô` if the
   degree of `t` is sufficiently negative, and the ideles of bounded degree lie in the product of `Fˣ` and a compact
   set.
2. **Successive minima** (`Functoriality.FunctionField.SuccessiveMinima`). Every `g ∈ GL_n(𝔸)` is a product
   `γ diag(t₁, …, tₙ) c` with `γ ∈ GL_n(F)`, ideles `tᵢ` of increasing degrees, and an element `c` of a compact set that
   does not depend on `g`. This is an argument of Minkowski, with the lattices of step 1.
3. **Reduction theory** (`Functoriality.Group.ReductionTheoryGL`). If the degrees of two consecutive ideles `tᵢ` are far
   from each other, then `g` is near a cusp. Otherwise `g` lies in `GL_n(F) aᶻ C`, where `a` is the scalar matrix of an
   idele whose degree is not `0`, and `C` is compact. So `GL_n` has reduction theory modulo the group `aᶻ`.
4. **Finiteness.** This file has the results for all groups that have reduction theory. The consequences for `GL_n` are
   in `Functoriality.Automorphic.CuspFormFiniteGL`.
5. **Semisimplicity.** Let `V` be the space of the cusp forms with a given central character. By step 4 they have
   compact support modulo the discrete group `Δ = GL_n(F) aᶻ`. So the integral of `conj(φ) ψ` over a fundamental domain
   for `Δ` is an inner product on `V`; if the character is not unitary, one needs a positive factor under the integral.
   Orthogonal complements exist because `V` is admissible, so `V` is semisimple
   (`Functoriality.Automorphic.DiscreteSemisimple`). Every admissible semisimple representation is a direct sum of
   irreducible representations with finite multiplicities (`Functoriality.Automorphic.IrreducibleDecomposition`). The
   result for cusp forms is in `Functoriality.Automorphic.CuspFormSemisimple`, and for `GL_n` in
   `Functoriality.Automorphic.CuspFormSemisimpleGL`. For unitary characters the inner product is invariant, because
   `GL_n(𝔸)` is unimodular (`Functoriality.Group.UnimodularGL`).

## References

* G. Harder, *Chevalley groups over function fields and automorphic forms*, Ann. of Math. 100 (1974), 249–306.
* C. Mœglin, J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge University Press, 1995, §I.2.
* Jihao Liu, preprint 2612.0205, Theorem 3.3 (pages 13, 14), needs these results for Levi subgroups.
-/

@[expose] public section

open Representation TauCeti
open scoped RestrictedProduct PlaceCompletionExtension TauCeti.PointTopology

namespace Functoriality

/-! ### Functions that are finite under a subgroup -/

section FiniteVectors

variable {H V : Type*} [Group H] [AddCommGroup V] [Module ℂ V]

/-- A left ideal of the group algebra has finite codimension if it contains the kernel of a linear map whose image has
finite dimension. -/
private theorem finiteDimensional_quotient_of_ker_le (f : MonoidAlgebra ℂ H →ₗ[ℂ] V) (hf : (LinearMap.range f).FG)
    {I : Ideal (MonoidAlgebra ℂ H)} (hI : LinearMap.ker f ≤ I.restrictScalars ℂ) :
    FiniteDimensional ℂ (MonoidAlgebra ℂ H ⧸ I) :=
  have := (Submodule.range_fg_iff_ker_cofg.1 hf).of_le hI
  Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ I)

/-- A vector of a representation of the group `H` is `H`-finite if and only if it is killed by a left ideal of finite
codimension in the group algebra `ℂ[H]`. -/
theorem isGFinite_iff_exists_ideal {ρ : Representation ℂ H V} {v : V} : ρ.IsGFinite v ↔
    ∃ I : Ideal (MonoidAlgebra ℂ H), FiniteDimensional ℂ (MonoidAlgebra ℂ H ⧸ I) ∧ ∀ r ∈ I, asAlgebraHom ρ r v = 0 := by
  -- the translates of `v` span the space of the vectors `r v` for `r ∈ ℂ[H]`
  have hv : LinearMap.range ((asAlgebraHom ρ).toLinearMap.flip v) = Submodule.span ℂ (Set.range fun h ↦ ρ h v) := by
    have h := congrArg (Submodule.map (LinearMap.applyₗ v)) (toSubmodule_range_asAlgebraHom ρ)
    rw [Submodule.map_span, ← Set.range_comp] at h
    refine Eq.trans ?_ h
    ext w
    simp
  rw [isGFinite_iff, ← hv]
  refine ⟨fun h ↦ ?_, fun ⟨I, hI, h⟩ ↦ ?_⟩
  · let I : Ideal (MonoidAlgebra ℂ H) :=
      { carrier := {r | asAlgebraHom ρ r v = 0}
        zero_mem' := by simp
        add_mem' := fun {r s} hr hs ↦ by simp_all
        smul_mem' := fun r s hs ↦ by simp_all }
    exact ⟨I, finiteDimensional_quotient_of_ker_le _ (Module.Finite.iff_fg.1 h) fun _ hr ↦ hr, fun _ hr ↦ hr⟩
  · have : (I.restrictScalars ℂ).CoFG := Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm
    exact Module.Finite.iff_fg.2 (Submodule.range_fg_iff_ker_cofg.2 (this.of_le h))

variable {T : Type} [Group T] {A : Subgroup T} {φ : T → ℂ}

/-- A function `φ` on the group `T` is **finite under the subgroup** `A` if its right translates by the elements of `A`
span a space of finite dimension, that is, if it is an `A`-finite vector for right translation. -/
abbrev IsFiniteUnder (A : Subgroup T) (φ : T → ℂ) : Prop :=
  IsGFinite ((rightTranslation T).comp A.subtype) φ

/-- A function on which `A` acts by a character is finite under `A`. -/
theorem isFiniteUnder_of_hasCentralCharacter {χ : A →* ℂˣ} (hφ : HasCentralCharacter A χ φ) : IsFiniteUnder A φ :=
  -- the right translates are multiples of `φ`
  .of_forall_apply_mem (W := ℂ ∙ φ) fun a ↦
    Submodule.mem_span_singleton.2 ⟨χ a, funext fun x ↦ (hφ.apply_mul a x).symm⟩

/-- For every character `χ` of `A` there is a left ideal of finite codimension in the group algebra `ℂ[A]` that kills
all functions on which `A` acts by `χ`. -/
private theorem exists_ideal_forall_hasCentralCharacter (χ : A →* ℂˣ) : ∃ I : Ideal (MonoidAlgebra ℂ A),
    FiniteDimensional ℂ (MonoidAlgebra ℂ A ⧸ I) ∧ ∀ φ : T → ℂ, HasCentralCharacter A χ φ →
      ∀ r ∈ I, asAlgebraHom ((rightTranslation T).comp A.subtype) r φ = 0 := by
  -- the ideal is the kernel of the extension of `χ` to the group algebra
  let f : MonoidAlgebra ℂ A →ₐ[ℂ] ℂ := MonoidAlgebra.lift ℂ ℂ A ((Units.coeHom ℂ).comp χ)
  have key {φ : T → ℂ} (hφ : HasCentralCharacter A χ φ) (r : MonoidAlgebra ℂ A) :
      asAlgebraHom ((rightTranslation T).comp A.subtype) r φ = f r • φ := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r s hr hs => rw [map_add, map_add, LinearMap.add_apply, hr, hs, add_smul]
    | single a c =>
      ext x
      simp [f, asAlgebraHom_single, hφ.apply_mul a x, mul_assoc]
  refine ⟨RingHom.ker (f : MonoidAlgebra ℂ A →+* ℂ), finiteDimensional_quotient_of_ker_le f.toLinearMap
    (IsNoetherian.noetherian _) fun r hr ↦ ?_, fun φ hφ r hr ↦ ?_⟩
  · simpa using hr
  · rw [key hφ, show f r = 0 from hr, zero_smul]

end FiniteVectors

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsGlobalFunctionField k F]
  {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {A Z : Subgroup (Points G (Adele k F))} {φ : Points G (Adele k F) → ℂ}

/-! ### Cuspidal functions -/

variable (k G) in
/-- The space of the **cuspidal functions**: the smooth functions on `G(F) \ G(𝔸)` whose constant terms along all proper
parabolic subgroups of `G` over `F` vanish. No finiteness condition is imposed. The cusp forms are the elements of this
space that are automorphic forms (`isCuspForm_iff_isAutomorphicForm_and_mem`). -/
def cuspidalFunctions : Subrepresentation (rightTranslation (Points G (Adele k F))) where
  toSubmodule :=
    { carrier := {φ | φ ∈ smoothFunctions (Points.rational k G).range ∧
        ∀ P : ParabolicSubgroup G, P < ⊤ → P.constantTerm φ = 0}
      zero_mem' := ⟨zero_mem (smoothFunctions (Points.rational k G).range).toSubmodule, fun P _ ↦ P.constantTerm_zero⟩
      add_mem' := fun {φ ψ} hφ hψ ↦ ⟨add_mem (S := Submodule ℂ (Points G (Adele k F) → ℂ)) hφ.1 hψ.1, fun P hP ↦ by
        rw [ParabolicSubgroup.constantTerm_add (fun γ _ ↦ hφ.1.2 _ ⟨γ, rfl⟩) (fun γ _ ↦ hψ.1.2 _ ⟨γ, rfl⟩)
          (isLocallyConstant_of_mem_smoothVectors hφ.1.1).continuous
          (isLocallyConstant_of_mem_smoothVectors hψ.1.1).continuous, hφ.2 P hP, hψ.2 P hP, add_zero]⟩
      smul_mem' := fun c φ hφ ↦ ⟨Submodule.smul_mem _ c hφ.1, fun P hP ↦ by
        rw [ParabolicSubgroup.constantTerm_smul (fun γ _ ↦ hφ.1.2 _ ⟨γ, rfl⟩), hφ.2 P hP, smul_zero]⟩ }
  apply_mem_toSubmodule g φ h := ⟨Subrepresentation.apply_mem_toSubmodule _ g h.1, fun P hP ↦ by
    rw [P.constantTerm_rightTranslation, h.2 P hP, map_zero]⟩

/-- The elements of the space of cuspidal functions. -/
theorem mem_cuspidalFunctions : φ ∈ cuspidalFunctions k G ↔ φ ∈ smoothFunctions (Points.rational k G).range ∧
    ∀ P : ParabolicSubgroup G, P < ⊤ → P.constantTerm φ = 0 :=
  .rfl

/-- The cusp forms are the cuspidal functions that are automorphic forms. -/
theorem isCuspForm_iff_isAutomorphicForm_and_mem :
    IsCuspForm φ ↔ IsAutomorphicForm φ ∧ φ ∈ cuspidalFunctions k G :=
  ⟨fun h ↦ ⟨h.toIsAutomorphicForm, automorphicForms_le_smoothFunctions k G h.toIsAutomorphicForm,
    h.constantTerm_eq_zero⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

variable (k G) in
/-- Cusp forms are cuspidal functions. -/
theorem cuspForms_le_cuspidalFunctions : cuspForms k G ≤ cuspidalFunctions k G :=
  fun _ h ↦ (isCuspForm_iff_isAutomorphicForm_and_mem.1 h).2

/-- **It is enough to test some of the parabolic subgroups**, as for cusp forms (`isCuspForm_iff_forall_mem`). -/
theorem mem_cuspidalFunctions_iff_forall_mem {S : Set (ParabolicSubgroup G)} (hS : ∀ P ∈ S, P < ⊤)
    (h : ∀ Q : ParabolicSubgroup G, Q < ⊤ → ∃ P ∈ S, ∃ γ : Points G F, Q.unipotentIdeal ≤ (γ • P).unipotentIdeal) :
    φ ∈ cuspidalFunctions k G ↔ φ ∈ smoothFunctions (Points.rational k G).range ∧
      ∀ P ∈ S, P.constantTerm φ = 0 := by
  refine ⟨fun hφ ↦ ⟨hφ.1, fun P hP ↦ hφ.2 P (hS P hP)⟩, fun ⟨hφ, h0⟩ ↦ ⟨hφ, fun Q hQ ↦ ?_⟩⟩
  obtain ⟨P, hP, γ, hγ⟩ := h Q hQ
  have hφF (γ : Points G F) (x : Points G (Adele k F)) : φ (Points.rational k G γ * x) = φ x := hφ.2 _ ⟨γ, rfl⟩ x
  refine ParabolicSubgroup.constantTerm_eq_zero_of_le (ParabolicSubgroup.unipotentPoints_le_unipotentPoints hγ _)
    (fun γ _ ↦ hφF γ) (isLocallyConstant_of_mem_smoothVectors hφ.1).continuous (funext fun g ↦ ?_)
  rw [← mul_inv_cancel_left (Points.rational k G γ) g, ParabolicSubgroup.constantTerm_smul_apply γ (hφF γ), h0 P hP]
  rfl

/-- Right translation by a central subgroup `A`, as an action of the group algebra `ℂ[A]`, commutes with right
translation by all elements. -/
private theorem commute_asAlgebraHom (hA : A ≤ Subgroup.center (Points G (Adele k F))) (r : MonoidAlgebra ℂ A)
    (g : Points G (Adele k F)) :
    Commute (asAlgebraHom ((rightTranslation (Points G (Adele k F))).comp A.subtype) r) (rightTranslation _ g) :=
  (commute_asAlgebraHom_of_forall_commute ((rightTranslation (Points G (Adele k F))).comp A.subtype)
    (fun a ↦ (show Commute g a from Subgroup.mem_center_iff.1 (hA a.2) g).map (rightTranslation _)) r).symm

/-- The cuspidal functions that are killed by the left ideal `I` of the group algebra `ℂ[A]`, where the elements `a` of
the central subgroup `A` act by right translation, `φ ↦ φ(· a)`. -/
noncomputable def cuspidalFunctionsOfIdeal (hA : A ≤ Subgroup.center (Points G (Adele k F)))
    (I : Ideal (MonoidAlgebra ℂ A)) : Subrepresentation (rightTranslation (Points G (Adele k F))) where
  toSubmodule := (cuspidalFunctions k G).toSubmodule ⊓
    ⨅ r ∈ I, LinearMap.ker (asAlgebraHom ((rightTranslation (Points G (Adele k F))).comp A.subtype) r)
  apply_mem_toSubmodule g φ h := by
    simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker] at h ⊢
    refine ⟨(cuspidalFunctions k G).apply_mem_toSubmodule g h.1, fun r hr ↦ ?_⟩
    exact (LinearMap.congr_fun (commute_asAlgebraHom hA r g).eq φ).trans
      ((congrArg (rightTranslation (Points G (Adele k F)) g) (h.2 r hr)).trans (map_zero _))

/-- The elements of the space of cuspidal functions that are killed by the ideal `I`. -/
theorem mem_cuspidalFunctionsOfIdeal {hA : A ≤ Subgroup.center (Points G (Adele k F))}
    {I : Ideal (MonoidAlgebra ℂ A)} : φ ∈ cuspidalFunctionsOfIdeal hA I ↔ φ ∈ cuspidalFunctions k G ∧
      ∀ r ∈ I, asAlgebraHom ((rightTranslation (Points G (Adele k F))).comp A.subtype) r φ = 0 := by
  rw [← Subrepresentation.mem_toSubmodule, ← Subrepresentation.mem_toSubmodule]
  simp [cuspidalFunctionsOfIdeal]

/-- The space of the **cusp forms with the character** `χ` under the central subgroup `Z` of `G(𝔸)`: the cusp forms `φ`
with `φ(g z) = χ(z) φ(g)` for `z ∈ Z`. If `Z` is the whole centre, then `χ` is a central character. -/
noncomputable def cuspFormsOfCharacter (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) (χ : Z →* ℂˣ) :
    Subrepresentation (rightTranslation (Points G (Adele k F))) where
  toSubmodule := (cuspForms k G).toSubmodule ⊓ centralCharacterSubmodule Z χ
  apply_mem_toSubmodule g _ h := ⟨(cuspForms k G).apply_mem_toSubmodule g h.1,
    mem_centralCharacterSubmodule.2 ((mem_centralCharacterSubmodule.1 h.2).rightTranslate hZ g)⟩

/-- The elements of the space of cusp forms with a given character. -/
theorem mem_cuspFormsOfCharacter {hZ : Z ≤ Subgroup.center (Points G (Adele k F))} {χ : Z →* ℂˣ} :
    φ ∈ cuspFormsOfCharacter hZ χ ↔ IsCuspForm φ ∧ HasCentralCharacter Z χ φ :=
  and_congr .rfl mem_centralCharacterSubmodule

/-- The cusp forms with a given character are cusp forms. -/
theorem cuspFormsOfCharacter_le (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) (χ : Z →* ℂˣ) :
    cuspFormsOfCharacter hZ χ ≤ cuspForms k G :=
  fun _ h ↦ (mem_cuspFormsOfCharacter.1 h).1

/-- The cusp forms with the character `χ` under `Z` have the restriction of `χ` as character under a smaller subgroup.
-/
theorem cuspFormsOfCharacter_le_of_le (hAZ : A ≤ Z) (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) (χ : Z →* ℂˣ) :
    cuspFormsOfCharacter hZ χ ≤ cuspFormsOfCharacter (hAZ.trans hZ) (χ.comp (Subgroup.inclusion hAZ)) :=
  fun _ h ↦ mem_cuspFormsOfCharacter.2 ⟨(mem_cuspFormsOfCharacter.1 h).1,
    (mem_cuspFormsOfCharacter.1 h).2.mono hAZ⟩

/-- **Cuspidal representations embed into the spaces of cusp forms with a given character**: if the central subgroup `Z`
acts on the cuspidal representation `π` by the character `χ`, then there is an injective intertwining map from `π` to
the space of the cusp forms with the character `χ`. -/
theorem IsCuspidal.exists_injective_cuspFormsOfCharacter {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Points G (Adele k F)) V} (hπ : IsCuspidal π)
    (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) {χ : Z →* ℂˣ} (hχ : ∀ (z : Z) v, π z v = (χ z : ℂ) • v) :
    ∃ f : π.IntertwiningMap (cuspFormsOfCharacter hZ χ).toRepresentation, Function.Injective f := by
  -- `π` is isomorphic to a space of cusp forms, and these have the character `χ`
  obtain ⟨S, hS, ⟨e⟩⟩ := hπ.exists_equiv
  let f : π.IntertwiningMap (rightTranslation _) := S.subtype.comp e.symm.toIntertwiningMap
  have hf (v : V) : f v = (e.symm v).1 := by simp [f]
  refine ⟨f.codRestrict _ fun v ↦ mem_cuspFormsOfCharacter.2 ⟨hf v ▸ hS (e.symm v).2,
    hasCentralCharacter_iff.2 fun z x ↦ ?_⟩, fun v w hvw ↦ e.symm.injective (Subtype.ext ?_)⟩
  · have := congrFun (IntertwiningMap.isIntertwining π _ f z v) x
    rw [hχ, map_smul] at this
    exact this.symm
  · simpa [hf] using congrArg Subtype.val hvw

/-! ### Harder's finiteness theorem -/

/-- The inclusion of a subrepresentation in a larger one. -/
private def inclusion {T : Type} [Group T] {S S' : Subrepresentation (rightTranslation T)} (h : S ≤ S') :
    S.toRepresentation.IntertwiningMap S'.toRepresentation :=
  ⟨Submodule.inclusion h, fun _ ↦ rfl⟩

/-- The inclusion of a subrepresentation in a larger one does not change the functions. -/
private theorem coe_inclusion {T : Type} [Group T] {S S' : Subrepresentation (rightTranslation T)} (h : S ≤ S')
    (φ : S.toSubmodule) : (inclusion h φ : T → ℂ) = φ :=
  rfl

namespace HasReductionTheory

/-- Near a cusp a function on `G(F) \ G(𝔸)` that is invariant under right translation by `K` is equal to its constant
term. -/
private theorem constantTerm_apply_eq_self {P : ParabolicSubgroup G} {K : OpenSubgroup (Points G (Adele k F))}
    {g : Points G (Adele k F)} (hφ : ∀ γ ∈ P.unipotentPoints F, ∀ x, φ (Points.rational k G γ * x) = φ x)
    (hK : ∀ u ∈ K, φ (g * u) = φ g) (hN : ∀ n ∈ P.unipotentPoints (Adele k F), ∃ γ ∈ P.unipotentPoints F,
      g⁻¹ * (Points.rational k G γ * n) * g ∈ K) : P.constantTerm φ g = φ g := by
  -- `φ(n g) = φ(γ n g) = φ(g u)` for the element `u = g⁻¹ γ n g` of `K`
  have h (n : P.unipotentPoints (Adele k F)) : φ (n * g) = φ g := by
    obtain ⟨γ, hγ, hu⟩ := hN n n.2
    rw [← hφ γ hγ, ← hK _ hu]
    group
  rw [P.constantTerm_apply, funext h, compactOpenMean_const]

/-- **The support of cuspidal functions.** Let `K` be an open subgroup of `G(𝔸)`. There is a compact set `C` such that
all cuspidal functions that are invariant under right translation by `K` vanish outside of `G(F) A C`. -/
theorem exists_isCompact_support (h : HasReductionTheory k G A) (K : OpenSubgroup (Points G (Adele k F))) :
    ∃ C : Set (Points G (Adele k F)), IsCompact C ∧ ∀ φ ∈ cuspidalFunctions k G, (∀ u ∈ K, ∀ x, φ (x * u) = φ x) →
      ∀ g, φ g ≠ 0 → ∃ γ : Points G F, ∃ a ∈ A, ∃ c ∈ C, g = Points.rational k G γ * a * c := by
  obtain ⟨C, hC, h⟩ := h.exists_isCompact K
  refine ⟨C, hC, fun φ hφ hK g hg ↦ (h g).resolve_right fun ⟨P, hP, hN⟩ ↦ hg ?_⟩
  -- near a cusp `φ(g)` is a constant term of `φ`
  rw [← constantTerm_apply_eq_self (fun γ _ ↦ hφ.1.2 _ ⟨γ, rfl⟩) (fun u hu ↦ hK u hu g) hN, hφ.2 P hP]
  rfl

/-- **The cuspidal functions of a fixed level are supported on finitely many double cosets** of `G(F) A` and `K`, for
every open subgroup `K` of `G(𝔸)`. -/
theorem exists_finset_support (h : HasReductionTheory k G A) (K : OpenSubgroup (Points G (Adele k F))) :
    ∃ s : Finset (Points G (Adele k F)), ∀ φ ∈ cuspidalFunctions k G, (∀ u ∈ K, ∀ x, φ (x * u) = φ x) →
      ∀ g, φ g ≠ 0 → ∃ γ : Points G F, ∃ a ∈ A, ∃ c ∈ s, ∃ u ∈ K, g = Points.rational k G γ * a * c * u := by
  obtain ⟨C, hC, h⟩ := h.exists_isCompact_support K
  -- the compact set `C` is covered by finitely many cosets `c K`
  obtain ⟨s, -, hs⟩ := hC.elim_nhds_subcover (fun c ↦ (c⁻¹ * ·) ⁻¹' (K : Set (Points G (Adele k F)))) fun c _ ↦
    (K.isOpen.preimage (continuous_const_mul _)).mem_nhds (by simp)
  refine ⟨s, fun φ hφ hK g hg ↦ ?_⟩
  obtain ⟨γ, a, ha, c, hc, rfl⟩ := h φ hφ hK g hg
  obtain ⟨c', hc', hu⟩ := Set.mem_iUnion₂.1 (hs hc)
  exact ⟨γ, a, ha, c', hc', _, hu, by group⟩

/-- **Harder's finiteness theorem.** Let `K` be an open subgroup of `G(𝔸)`. There is a number `N` such that for every
left ideal `I` of finite codimension `d` in the group algebra `ℂ[A]` the cuspidal functions that are killed by `I` and
invariant under right translation by `K` form a space of dimension at most `N d`. -/
theorem exists_forall_rank_inf_invariants_le (h : HasReductionTheory k G A)
    (K : OpenSubgroup (Points G (Adele k F))) :
    ∃ N : ℕ, ∀ I : Ideal (MonoidAlgebra ℂ A), FiniteDimensional ℂ (MonoidAlgebra ℂ A ⧸ I) →
      Module.rank ℂ ↥((cuspidalFunctionsOfIdeal h.le_center I).toSubmodule ⊓
        invariants ((rightTranslation (Points G (Adele k F))).comp K.toSubgroup.subtype)) ≤
          (N * Module.finrank ℂ (MonoidAlgebra ℂ A ⧸ I) : ℕ) := by
  obtain ⟨s, hs⟩ := h.exists_finset_support K
  refine ⟨s.card, fun I _ ↦ ?_⟩
  -- let `W` be a complement of `I`; then `φ` is determined by the values `(w φ)(c)` for `w ∈ W` and `c ∈ s`
  obtain ⟨W, hW⟩ := (I.restrictScalars ℂ).exists_isCompl
  let e : (MonoidAlgebra ℂ A ⧸ I) ≃ₗ[ℂ] W :=
    (Submodule.Quotient.restrictScalarsEquiv ℂ I).symm.trans (Submodule.quotientEquivOfIsCompl _ W hW)
  have : FiniteDimensional ℂ W := e.finiteDimensional
  let ρ := asAlgebraHom ((rightTranslation (Points G (Adele k F))).comp A.subtype)
  let Φ : (Points G (Adele k F) → ℂ) →ₗ[ℂ] s → Module.Dual ℂ W :=
    { toFun φ c := .proj (c : Points G (Adele k F)) ∘ₗ ρ.toLinearMap.flip φ ∘ₗ W.subtype
      map_add' φ ψ := by ext; simp
      map_smul' z φ := by ext; simp }
  have hΦ (φ) (hφ : φ ∈ cuspidalFunctionsOfIdeal h.le_center I) (hφK : ∀ u ∈ K, ∀ x, φ (x * u) = φ x)
      (hφ0 : Φ φ = 0) : φ = 0 := by
    obtain ⟨hφ, hφI⟩ := mem_cuspidalFunctionsOfIdeal.1 hφ
    have h0 {c : Points G (Adele k F)} (hc : c ∈ s) (r : MonoidAlgebra ℂ A) : ρ r φ c = 0 := by
      obtain ⟨i, hi, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top (x := r))
      rw [map_add, LinearMap.add_apply, hφI i hi, zero_add]
      simpa [Φ] using DFunLike.congr_fun (congrFun hφ0 ⟨c, hc⟩) ⟨w, hw⟩
    funext g
    by_contra hg
    -- at a point `g = γ a c u` of the support we have `φ(g) = φ(c a) = 0`
    obtain ⟨γ, a, ha, c, hc, u, hu, rfl⟩ := hs φ hφ hφK g hg
    refine hg ((hφK u hu _).trans ?_)
    rw [mul_assoc, hφ.1.2 _ ⟨γ, rfl⟩, ← Subgroup.mem_center_iff.1 (h.le_center ha) c]
    simpa [ρ, asAlgebraHom_single] using h0 hc (.single ⟨a, ha⟩ 1)
  refine (LinearMap.rank_le_of_injective (Φ.domRestrict _) ((injective_iff_map_eq_zero _).2 ?_)).trans_eq ?_
  · exact fun φ hφ0 ↦ Subtype.ext (hΦ φ φ.2.1 (fun u hu ↦ congrFun (φ.2.2 ⟨u, hu⟩)) hφ0)
  · rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype, e.finrank_eq]
    simp

/-- The cuspidal functions of a given level that are killed by an ideal of finite codimension in the group algebra of
`A` form a space of finite dimension. -/
theorem finiteDimensional_cuspidalFunctionsOfIdeal_inf_invariants (h : HasReductionTheory k G A)
    (I : Ideal (MonoidAlgebra ℂ A)) [FiniteDimensional ℂ (MonoidAlgebra ℂ A ⧸ I)]
    (K : OpenSubgroup (Points G (Adele k F))) :
    FiniteDimensional ℂ ↥((cuspidalFunctionsOfIdeal h.le_center I).toSubmodule ⊓
      invariants ((rightTranslation (Points G (Adele k F))).comp K.toSubgroup.subtype)) :=
  let ⟨_, hN⟩ := h.exists_forall_rank_inf_invariants_le K
  Module.rank_lt_aleph0_iff.1 ((hN I inferInstance).trans_lt Cardinal.natCast_lt_aleph0)

/-- The cuspidal functions that are killed by an ideal of finite codimension in the group algebra of `A` form an
admissible representation. -/
theorem isAdmissible_cuspidalFunctionsOfIdeal (h : HasReductionTheory k G A) (I : Ideal (MonoidAlgebra ℂ A))
    [FiniteDimensional ℂ (MonoidAlgebra ℂ A ⧸ I)] :
    (cuspidalFunctionsOfIdeal h.le_center I).toRepresentation.IsAdmissible := by
  refine isAdmissible_iff.2 ⟨⟨fun φ ↦ ?_⟩, fun U _ ↦ ?_⟩
  · rw [Subrepresentation.stabilizer_toRepresentation]
    exact mem_smoothVectors_iff.1 (mem_cuspidalFunctionsOfIdeal.1 φ.2).1.1.1
  · have := h.finiteDimensional_cuspidalFunctionsOfIdeal_inf_invariants I U
    exact Module.Finite.equiv (Subrepresentation.infInvariantsEquiv _ _)

/-- **Cusp forms are the cuspidal functions that are finite under `A`**: a function `φ` on `G(𝔸)` is a cusp form if and
only if it is smooth, invariant under `G(F)` and finite under `A`, and its constant terms along all proper parabolic
subgroups vanish. The admissibility that belongs to the definition of cusp forms follows from these conditions. -/
theorem isCuspForm_iff (h : HasReductionTheory k G A) : IsCuspForm φ ↔
    φ ∈ smoothFunctions (Points.rational k G).range ∧ IsFiniteUnder A φ ∧
      ∀ P : ParabolicSubgroup G, P < ⊤ → P.constantTerm φ = 0 := by
  refine ⟨fun hφ ↦ ⟨automorphicForms_le_smoothFunctions k G hφ.toIsAutomorphicForm, ?_, hφ.constantTerm_eq_zero⟩,
    fun ⟨hφ, hA, h0⟩ ↦ ⟨?_, h0⟩⟩
  · -- let `U` be a compact open subgroup that fixes `φ`; the vectors fixed by `U` in the representation generated by
    -- `φ` form a space of finite dimension that is stable under the central subgroup `A`
    obtain ⟨U, hU, hφU⟩ := hφ.toIsAutomorphicForm.exists_isCompact_openSubgroup
    let S := (rightTranslation (Points G (Adele k F))).cyclicSubrepresentation φ
    have : S.toRepresentation.IsAdmissible := hφ.admissible
    have := IsAdmissible.finite_invariants (ρ := S.toRepresentation) U hU
    refine .of_mem (W := (invariants (S.toRepresentation.comp U.toSubgroup.subtype)).map S.toSubmodule.subtype) ?_
      ⟨⟨φ, mem_cyclicSubrepresentation_self φ⟩, ?_, rfl⟩
    · rintro ⟨a, ha⟩ _ ⟨ψ, hψ, rfl⟩
      refine ⟨S.toRepresentation a ψ, (mem_invariants _ _).2 fun u ↦ ?_, rfl⟩
      have hau : (u : Points G (Adele k F)) * a = a * u := Subgroup.mem_center_iff.1 (h.le_center ha) u
      have := (mem_invariants _ _).1 hψ u
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply] at this ⊢
      rw [← mul_apply_eq_comp, ← map_mul, hau, map_mul, mul_apply_eq_comp, this]
    · exact (mem_invariants _ _).2 fun u ↦ Subtype.ext (funext (hφU u u.2))
  · -- `φ` lies in the admissible representation of the cuspidal functions that are killed by some ideal
    obtain ⟨I, hI, hφI⟩ := isGFinite_iff_exists_ideal.1 hA
    exact .of_mem (h.isAdmissible_cuspidalFunctionsOfIdeal I) (mem_cuspidalFunctionsOfIdeal.2 ⟨⟨hφ, h0⟩, hφI⟩)
      fun γ ↦ hφ.2 _ ⟨γ, rfl⟩

/-- The cusp forms with a character under `Z` are the cuspidal functions with this character, if `Z` contains `A`. -/
theorem mem_cuspFormsOfCharacter_iff (h : HasReductionTheory k G A) (hAZ : A ≤ Z)
    {hZ : Z ≤ Subgroup.center (Points G (Adele k F))} {χ : Z →* ℂˣ} :
    φ ∈ cuspFormsOfCharacter hZ χ ↔ φ ∈ cuspidalFunctions k G ∧ HasCentralCharacter Z χ φ :=
  mem_cuspFormsOfCharacter.trans <| and_congr_left fun hχ ↦ h.isCuspForm_iff.trans
    ⟨fun hφ ↦ ⟨hφ.1, hφ.2.2⟩, fun hφ ↦ ⟨hφ.1, isFiniteUnder_of_hasCentralCharacter (hχ.mono hAZ), hφ.2⟩⟩

/-- If `Z` contains `A`, then the cusp forms with a given character of `Z` are killed by an ideal of finite codimension
in the group algebra of `A`. -/
private theorem exists_ideal_cuspFormsOfCharacter_le (hAZ : A ≤ Z) (hZ : Z ≤ Subgroup.center (Points G (Adele k F)))
    (χ : Z →* ℂˣ) : ∃ I : Ideal (MonoidAlgebra ℂ A), FiniteDimensional ℂ (MonoidAlgebra ℂ A ⧸ I) ∧
      cuspFormsOfCharacter hZ χ ≤ cuspidalFunctionsOfIdeal (hAZ.trans hZ) I := by
  obtain ⟨I, hI, hχ⟩ := exists_ideal_forall_hasCentralCharacter (χ.comp (Subgroup.inclusion hAZ))
  refine ⟨I, hI, fun φ hφ ↦ mem_cuspidalFunctionsOfIdeal.2 ⟨?_, hχ φ ((mem_cuspFormsOfCharacter.1 hφ).2.mono hAZ)⟩⟩
  exact cuspForms_le_cuspidalFunctions k G (cuspFormsOfCharacter_le hZ χ hφ)

/-- **The cusp forms of a given level with a given character form a space of finite dimension**: if `Z` contains `A`,
then for every character `χ` of `Z` and every open subgroup `K` of `G(𝔸)` the cusp forms with the character `χ` that are
invariant under right translation by `K` form a space of finite dimension. -/
theorem finiteDimensional_cuspFormsOfCharacter_inf_invariants (h : HasReductionTheory k G A) (hAZ : A ≤ Z)
    (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) (χ : Z →* ℂˣ) (K : OpenSubgroup (Points G (Adele k F))) :
    FiniteDimensional ℂ ↥((cuspFormsOfCharacter hZ χ).toSubmodule ⊓
      invariants ((rightTranslation (Points G (Adele k F))).comp K.toSubgroup.subtype)) := by
  obtain ⟨I, _, hI⟩ := exists_ideal_cuspFormsOfCharacter_le hAZ hZ χ
  have := h.finiteDimensional_cuspidalFunctionsOfIdeal_inf_invariants I K
  exact Submodule.finiteDimensional_of_le (inf_le_inf_right _ hI)

/-- **The cusp forms with a given character of `Z` form an admissible representation**, if `Z` contains `A`. -/
theorem isAdmissible_cuspFormsOfCharacter (h : HasReductionTheory k G A) (hAZ : A ≤ Z)
    (hZ : Z ≤ Subgroup.center (Points G (Adele k F))) (χ : Z →* ℂˣ) :
    (cuspFormsOfCharacter hZ χ).toRepresentation.IsAdmissible := by
  obtain ⟨I, _, hI⟩ := exists_ideal_cuspFormsOfCharacter_le hAZ hZ χ
  have := h.isAdmissible_cuspidalFunctionsOfIdeal I
  exact .of_injective (inclusion hI) (Submodule.inclusion_injective hI)

/-- **Finite multiplicity**: for every irreducible representation `π` of `G(𝔸)` the space of intertwining maps from `π`
to the space of all cusp forms has finite dimension. The reason is that all these maps have values in the cusp forms
with the central character of `π`. -/
theorem hasFiniteMultiplicities_cuspForms (h : HasReductionTheory k G A) :
    (cuspForms k G).toRepresentation.HasFiniteMultiplicities := by
  refine .of_forall fun V _ _ π hπ ↦ ?_
  -- if there is a nonzero map, then `π` is cuspidal, and so it has a central character `ω`
  by_cases h0 : ∃ f : π.IntertwiningMap (cuspForms k G).toRepresentation, f ≠ 0
  swap
  · have : Subsingleton (π.IntertwiningMap (cuspForms k G).toRepresentation) :=
      subsingleton_of_forall_eq 0 (by simpa using h0)
    infer_instance
  have hπ' := (isCuspidal_iff_exists_ne_zero.2 ⟨hπ, h0⟩).isAutomorphic
  -- all maps have values in the admissible representation of the cusp forms with the character `ω`
  let S := cuspFormsOfCharacter (k := k) (G := G) le_rfl hπ'.centralCharacter
  have := h.isAdmissible_cuspFormsOfCharacter h.le_center le_rfl hπ'.centralCharacter
  have : NonarchimedeanGroup (Points G (Adele k F)) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  obtain ⟨U, hU⟩ := (NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup (G := Points G (Adele k F))).ex_mem
  have : FiniteDimensional ℂ (π.IntertwiningMap S.toRepresentation) :=
    IsIrreducible.finiteDimensional_intertwiningMap_of_isAdmissible ⟨U, hU⟩
  let i : S.toRepresentation.IntertwiningMap (cuspForms k G).toRepresentation := inclusion (cuspFormsOfCharacter_le _ _)
  refine Module.Finite.of_surjective (IntertwiningMap.llcomp _ _ _ i) fun f ↦ ?_
  refine ⟨((cuspForms k G).subtype.comp f).codRestrict S fun v ↦ ?_, ?_⟩
  · have hv : ((cuspForms k G).subtype.comp f) v = f v := by simp
    exact mem_cuspFormsOfCharacter.2 ⟨hv ▸ (f v).2, hπ'.hasCentralCharacter ((cuspForms k G).subtype.comp f) v⟩
  · refine DFunLike.ext _ _ fun v ↦ Subtype.ext ?_
    simp [← IntertwiningMap.comp_def, i, coe_inclusion]

end HasReductionTheory

end Functoriality
